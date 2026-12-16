"""Assemble pinned evidence without running any program supplied by a referenced repository."""
import argparse
import csv
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter

ROOT = Path(__file__).resolve().parents[1]
BASE = "5f72bfa81db6e7b64c60b39397577722c660e150"
GIBBS = "Qatlib.Papers.GibbsSampl26.FiniteModels."
SIGNER = "c4febd5384344dede495e9ba83f35403f03565317ce7324c96f1a1aa29e39331"
PAYLOAD = "f868f8bc7fa91324deee69a7f43599970ae8ca0b8c57278d92301dd7c68985fe"
GRAPH = "7b3b36d14a9360ae179c42406e5298738ed5d72da36113254d6f4ea5cfdc33d8"
META = "fb45d68dc4fe918be3ea062bd96cdbcee7c6befab3c92299f65a40f12f9ba4ef"
ARCHIVES = "https://lake-cache.quantum-atlas.ai/artifacts/quantum-atlas-ai/qatlib/"


def require(value, reason):
    if not value:
        raise ValueError(reason)


def digest(path):
    require(path.is_file() and not path.is_symlink(), f"Missing or non-regular file: {path}")
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def checked(path, expected):
    require(digest(path) == expected, f"Digest mismatch for {path}")
    return path


def load(path):
    return json.loads(path.read_bytes())


def write(path, data):
    with path.open("x") as f:
        print(json.dumps(data, indent=2, sort_keys=True), file=f)


def safe_name(path):
    require(re.fullmatch(r"[a-zA-Z0-9_.-]+(?:/[a-zA-Z0-9_.-]+)*", path)
            and not {".", ".."}.intersection(path.split("/")), f"Unexpected path {path}")
    return path


def transfer(url, path, expected, size, *, exact=True):
    """Use only HTTPS, never a GitHub token. Never accept a truncated file."""
    path.parent.mkdir(parents=True, exist_ok=True)
    if not path.exists():
        with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as temp:
            name = Path(temp.name)
        try:
            subprocess.run(["curl", "--disable", "-fsSL", "--proto", "=https", "--proto-redir", "=https",
                            "--connect-timeout", "10", "--retry", "3", "--retry-delay", "2",
                            "--max-time", "600" if size > 100_000_000 else "100",
                            "--max-filesize", str(size), "--output", name, url], check=True)
            checked(name, expected)
            require(not exact or name.stat().st_size == size, f"Size mismatch for {path}")
            os.replace(name, path)
        finally:
            name.unlink(missing_ok=True)
    checked(path, expected)
    require(not exact or path.stat().st_size == size, f"Size mismatch for {path}")


def pin(remote):
    name = safe_name(remote["repo"])
    tag = safe_name(remote["tag"])
    require(name.startswith("quantum-atlas-ai/") and name.count("/") == 1, name)
    require(re.fullmatch("[0-9a-f]{40}", remote["commit"]), "Expected a full commit")
    ref = "refs/tags/" + tag
    # ls-remote resolves annotated and lightweight tags and never checks out upstream code.
    for attempt in range(3):
        proc = subprocess.run(["git", "ls-remote", "--exit-code", "--tags",
                               "https://github.com/" + name + ".git", ref, ref + "^{}"],
                              text=True, capture_output=True, timeout=60, env={**os.environ, "GIT_TERMINAL_PROMPT": "0"})
        if not proc.returncode:
            break
    require(proc.returncode == 0, f"Tag lookup failed for {name} {tag}")
    refs = {line.split()[1]: line.split()[0] for line in proc.stdout.splitlines()}
    require(ref in refs and refs.get(ref + "^{}", refs[ref]) == remote["commit"], "Tag moved: " + tag)


def asset_url(r, name):
    return f"https://github.com/{r['repo']}/releases/download/{r['tag']}/{safe_name(name)}"


def validate_manifest(key, r, root):
    if r["kind"] == "source":
        return
    assets = r["assets"]
    if key == "arm-p181":
        data = load(root / "p181-manifest.json")
        require(data["scope"] == "full" and data["proof_commit"] == r["commit"], "Wrong p181 proof")
        require(data["toolchain"] == (root / "lean-toolchain").read_text().strip(), "p181 toolchain")
        require(data["lake_manifest_sha256"] == r["files"]["lake-manifest.json"], "p181 dependency lock")
        require(len(data["parts"]) == 16, "p181 shard count")
        items = [data["common"], *data["parts"]]
        require({x["archive"] for x in items} == set(assets) - {"p181-manifest.json"}, "p181 inventory")
        for x in items:
            require(assets[x["archive"]] == dict(sha256=x["sha256"], bytes=x["bytes"]), "p181 hash or size")
    elif key == "arm-9053":
        archive = "9053-proof-v1.tar.zst"
        require((root / (archive + ".sha256")).read_text().split() == [assets[archive]["sha256"], archive],
                "9053 proof checksum")
    else:
        raise ValueError("No release validator for " + key)


def referenced(key, r, root, payload=False, shard=None):
    pin(r)
    root.mkdir(parents=True, exist_ok=False)
    for name, h in r["files"].items():
        url = f"https://raw.githubusercontent.com/{r['repo']}/{r['commit']}/{safe_name(name)}"
        transfer(url, root / name, h, 4_000_000, exact=False)
    selected = []
    if r["kind"] == "release":
        assets = r["assets"]
        index = {"arm-p181": "p181-manifest.json", "arm-9053": "9053-proof-v1.tar.zst.sha256"}[key]
        def fetch(name):
            item = assets[name]
            transfer(asset_url(r, name), root / name, item["sha256"], item["bytes"])
        fetch(index)
        validate_manifest(key, r, root)
        if payload:
            if key == "arm-p181":
                require(shard is not None and 0 <= shard < 16, "Select one p181 shard (0 to 15)")
                selected = ["p181-common.tar.zst", f"p181-shard-{shard:02d}.tar.zst"]
            else:
                selected = ["9053-proof-v1.tar.zst"]
            for name in selected:
                fetch(name)
    return dict(repository=r["repo"], tag=r["tag"], commit=r["commit"], scope=r["scope"],
                checked_files=sorted(r["files"]), checked_payloads=selected, proof_replayed=False)


def signed_scope(root=ROOT):
    e = root / "evidence"
    pub = checked(e / "release.pub", SIGNER)
    with gzip.open(e / "receipt.json.gz") as f:
        raw = f.read(20_000_000)
        require(not f.read(1) and hashlib.sha256(raw).hexdigest() == PAYLOAD, "Unexpected release evidence")
    with tempfile.TemporaryDirectory() as folder:
        msg = Path(folder) / "signed.json"
        msg.write_bytes(raw)
        subprocess.run(["openssl", "pkeyutl", "-verify", "-rawin", "-pubin", "-inkey", pub,
                        "-in", msg, "-sigfile", e / "receipt.sig"], check=True)
    receipt = json.loads(raw)
    require(receipt["schema"] == "qatlib.verification-receipt.v1", "Wrong receipt schema")
    source = receipt["source"]
    require(source["tree"] == "b9ea9c35115311fbbd1e1ce6c1a3725cec5379de", "Wrong source tree")
    require(all(x == "success" for x in receipt["gate_status"].values()), "Upstream gates incomplete")
    require(receipt["audit"]["declarations"] == 423644 and receipt["audit"]["modules"] == 14915, "Audit scope")
    checked(e / "axiom_audit.log", receipt["audit"]["log_sha256"])
    checked(root / "lake-manifest.json", source["lock_sha256"])
    checked(root / "lakefile.toml", "4aa0eba72811e999438678e7c876a74f50d26b2c21662caa0a30ee5577fab0c9")
    require((root / "lean-toolchain").read_text().strip() == source["toolchain"], "Lean pin")
    for name in ("scripts/lint.lean", "scripts/audit.lean"):
        checked(root / name, source["driver_sha256"][name])
    graph = load(checked(e / "scope.json", GRAPH))
    rows = {r["module"]: r for r in receipt["module_evidence"]}
    require(len(rows) == 14915 and len(graph) == 281, "Inventory mismatch")
    require(set(TopologicalSorter(graph).static_order()) == set(graph), "Missing import")
    model = {k for k in graph if k.startswith(GIBBS)}
    require(len(model) == 213, "Model inventory mismatch")
    seen = set()
    todo = list(model)
    while todo:
        item = todo.pop()
        if item not in seen:
            seen.add(item)
            todo.extend(graph[item])
    require(seen == set(graph), "Extraneous inputs")
    wanted = {}
    for m in sorted(graph):
        row = rows[m]
        require(row["path"] == m.replace(".", "/") + ".lean", "Module path")
        require(re.fullmatch("[0-9a-f]{16}[.]ltar", row["archive"]), "Archive name")
        wanted[m] = row
        if m in model:
            checked(root / row["path"], row["source_sha256"])
    actual = {(p.relative_to(root)).as_posix() for p in (root / "Qatlib").rglob("*.lean")}
    expect = {rows[m]["path"] for m in model}
    require(actual == expect or actual == {r["path"] for r in wanted.values()}, "Unexpected or missing source")
    if actual != expect:
        for m in set(graph)-model:
            checked(root / rows[m]["path"], rows[m]["source_sha256"])
    checked(root / "Qatlib.lean", "727610743d3c9c12e493dfeebefae5f162ce05f12317cf5fd5af988ca88e60ae")
    meta = root / "metadata/GibbsSampl26"
    provenance = load(checked(meta / "provenance.json", META))
    for name, h in provenance["files"].items():
        checked(meta / safe_name(name), h)
    with (meta / "declarations.csv").open() as f:
        names = list(csv.DictReader(f))
    require(len(names) == len({x["fqn"] for x in names}) == 2116, "Declaration coverage")
    require({x["module"] for x in names} <= model, "Unexpected declaration provider")
    for x in names:
        row = wanted[x["module"]]
        require(x["file"] == row["path"] and x["source_sha256"] == row["source_sha256"], x["fqn"])
    return wanted


def materialize(root=ROOT):
    scope = signed_scope(root)
    deps = [r for m,r in scope.items() if not m.startswith(GIBBS)]
    def get(r):
        path = r["path"]
        transfer(f"https://raw.githubusercontent.com/quantum-atlas-ai/qatlib/{BASE}/{path}",
                 root / path, r["source_sha256"], 8_000_000, exact=False)
    with ThreadPoolExecutor(max_workers=6) as pool:
        list(pool.map(get, deps))
    signed_scope(root)


def native(out, cache=None):
    rows = signed_scope()
    root = out / "gibbs"
    root.mkdir()
    for item in ("evidence", "metadata", "Qatlib", "verification", "scripts", "docs"):
        shutil.copytree(ROOT / item, root / item, ignore=shutil.ignore_patterns("__pycache__"))
    for item in ("LICENSE", "NOTICE", "Qatlib.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        shutil.copy2(ROOT / item, root / item)
    blobs = root / "artifacts"
    blobs.mkdir()
    def get(r):
        name, h = r["archive"], r["archive_sha256"]
        dst = blobs / name
        if cache and (cache / name).is_file():
            shutil.copyfile(checked(cache / name, h), dst)
        else:
            transfer(ARCHIVES + name[:-5] + ".art", dst, h, 100_000_000, exact=False)
        return checked(dst, h).stat().st_size
    with ThreadPoolExecutor(max_workers=8) as pool:
        sizes = list(pool.map(get, rows.values()))
    require(sum(sizes) == 36_876_831, "Unexpected total size")
    with (root / "outputs.jsonl").open("x") as f:
        print(json.dumps("2026-03-17"), file=f)
        for row in sorted(rows.values(), key=lambda r:r["dep_hash"]):
            print(json.dumps([row["dep_hash"], row["archive"]],separators=(",",":")),file=f)
    return dict(mode="signed-release-subset", commit=BASE, model_modules=213, shared_modules=68,
                registered=2116, archives=len(rows), bytes=sum(sizes), original_receipt_sha256=PAYLOAD,
                original_audit_scope="full release", fresh_proof_replay=False)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=["check", "prepare", "catalogue", "gibbs", "mub", "arm-9053", "arm-p181"])
    parser.add_argument("--out", type=Path)
    parser.add_argument("--cache", type=Path)
    parser.add_argument("--shard", type=int)
    args=parser.parse_args()
    if args.mode == "check":
        signed_scope()
        print("Signed module and declaration inventory verified")
        return
    if args.mode == "prepare":
        materialize()
        return
    if not args.out or args.out.exists():
        parser.error("Provide a new output directory with --out")
    if args.mode == "arm-p181" and (args.shard is None or not 0 <= args.shard <= 15):
        parser.error("p181 requires --shard 0 to 15")
    if args.mode != "arm-p181" and args.shard is not None:
        parser.error("--shard applies only to arm-p181")
    args.out.mkdir(parents=True)
    catalogue=load(ROOT / "catalogue.json")
    shutil.copy2(ROOT / "catalogue.json",args.out)
    records={}
    if args.mode in ("catalogue","gibbs"):
        records["gibbs"]=native(args.out, args.cache)
    if args.mode != "gibbs":
        for key in sorted(catalogue) if args.mode=="catalogue" else [args.mode]:
            records[key]=referenced(key,catalogue[key],args.out/key,args.mode!="catalogue",args.shard)
    write(args.out/"report.json",dict(mode=args.mode,records=records,repository_commit=os.getenv("GITHUB_SHA")))
    files=sorted(p for p in args.out.rglob("*") if p.is_file())
    with (args.out/"SHA256SUMS").open("x") as f:
        for p in files:
            print(f"{digest(p)}  {p.relative_to(args.out).as_posix()}",file=f)
    print(json.dumps(records,indent=2))


if __name__=="__main__":
    main()
