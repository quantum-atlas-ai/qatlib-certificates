"""Explicit source checks only. A failed run never produces an accepted bundle."""
from pathlib import Path
import argparse
import os
import re
import shutil
import subprocess
import time

from certificates import ROOT, GIBBS, digest, materialize, require, signed_scope, write


def check_axioms(text, names):
    for name in names:
        match = re.search(r"'" + re.escape(name) +
                          r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", text)
        require(match, f"No axiom report for {name}")
        axioms = {k.strip() for k in (match[1] or "").split(",") if k.strip()}
        require(axioms <= {"propext", "Classical.choice", "Quot.sound"}, name)


def run(mode, dest):
    require(not dest.exists(), "Use a fresh output directory")
    dest.mkdir(parents=True)
    events = []
    def invoke(label, *cmd, env=None):
        log = dest / (label + ".log")
        start = time.monotonic()
        with log.open("xb") as stream:
            p = subprocess.run(cmd, cwd=ROOT, env=env, stdout=stream, stderr=subprocess.STDOUT)
        events.append(dict(args=cmd, seconds=round(time.monotonic()-start, 3), exit=p.returncode, sha256=digest(log)))
        text = log.read_text(errors="replace")
        print(label, p.returncode, text[-1500:], flush=True)
        p.check_returncode()
        return text
    version = invoke("version", "lean", "--version")
    require("version 4.35.0," in version, "Unexpected Lean")
    if mode == "tao":
        output = dest / "lib/Certificates/MUB/TaoMinors.olean"
        output.parent.mkdir(parents=True)
        source = "Certificates/MUB/TaoMinors.lean"
        invoke("build", "lean", "-j2", "-M4096", "-DwarningAsError=true", "--root=.", "-o", str(output), source)
        text = invoke("consumer", "lean", "-j2", "-M4096", "-DwarningAsError=true", "verification/Tao.lean",
                      env=dict(os.environ, LEAN_PATH=str((dest / "lib").resolve())))
        check_axioms(text, ["Certificates.MUB.TaoMinors." + n for n in ("covers","norm_table")])
        for item in (source, "verification/Tao.lean", "lean-toolchain", "NOTICE", "LICENSE"):
            (dest / item).parent.mkdir(exist_ok=True, parents=True)
            shutil.copy2(ROOT / item, dest / item)
        require(output.is_file(), "Missing Tao artifact")
    else:
        require(mode == "gibbs-source" and os.getenv("REBUILD_CONFIRM") == "REBUILD 213",
                "A full Gibbs source run needs explicit confirmation")
        require(not (ROOT / ".lake/build").exists(), "Use a fresh checkout for a source run")
        materialize()
        invoke("prepare", "lake", "exe", "get_cache", "--no-qatlib")
        text = invoke("build", "lake", "--no-cache", "build", "--wfail", "Qatlib")
        rows = signed_scope()
        built = re.findall(r"\[\d+/\d+\] Built (Qatlib(?:\.[^\s:]+)?)(?:\s|$)", text)
        require(len(built) == 282 and set(built) == set(rows) | {"Qatlib"}, "Source run incomplete")
        invoke("lint", "lake", "lint")
        audit = invoke("audit", "lake", "exe", "audit")
        require(re.search(r"AXIOM_AUDIT_OK modules=282 declarations=[1-9]\d* public=[1-9]\d* private=[1-9]\d*", audit),
                "Audit count mismatch")
        call = invoke("consumer", "lake", "--no-build", "lean", "verification/Corner.lean")
        check_axioms(call, [GIBBS+"ThreeLevelGramCertificateCorner.cornerGram_sandwich"])
        outlib = ROOT / ".lake/build/lib/lean"
        for m in rows:
            for suffix in (".olean",".olean.server",".olean.private",".ilean"):
                require((outlib / (m.replace(".","/")+suffix)).is_file(), m+suffix)
        invoke("pack", "tar", "--zstd", "-cf", str((dest / "compiled.tar.zst").resolve()), "-C", str(outlib),
               "Qatlib", "Qatlib.olean")
        shutil.copytree(ROOT / "metadata", dest / "metadata")
        for item in ("lean-toolchain","lakefile.toml","lake-manifest.json","NOTICE","LICENSE"):
            shutil.copy2(ROOT / item, dest / item)
    write(dest / "report.json", dict(mode=mode, commit=os.environ.get("GITHUB_SHA"), events=events))
    files=sorted(p for p in dest.rglob("*") if p.is_file())
    with (dest / "SHA256SUMS").open("x") as f:
        for p in files:
            print(f"{digest(p)}  {p.relative_to(dest).as_posix()}", file=f)


if __name__ == "__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("mode",choices=("tao","gibbs-source"))
    parser.add_argument("--out",type=Path,required=True)
    args=parser.parse_args()
    run(args.mode,args.out)
