import hashlib
import itertools
import json
from pathlib import Path
import re
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import certificates as c
from rebuild import check_axioms


class Check(unittest.TestCase):
    def test_signed_source_and_catalogue(self):
        rows = c.signed_scope()
        self.assertEqual(281, len(rows))
        self.assertEqual(213, sum(k.startswith(c.GIBBS) for k in rows))
        self.assertEqual(281, len({r["archive"] for r in rows.values()}))
        self.assertEqual(281, len({r["dep_hash"] for r in rows.values()}))
        self.assertEqual(set(rows), set(re.findall(r"^public import (\S+)$",
                         (ROOT / "Qatlib.lean").read_text(), re.M)))
        for key, r in c.load(ROOT / "catalogue.json").items():
            self.assertRegex(r["commit"], r"^[0-9a-f]{40}$")
            self.assertTrue(r["tag"])
            for name in r["files"]:
                c.safe_name(name)
            for name, asset in r.get("assets", {}).items():
                c.safe_name(name)
                self.assertRegex(asset["sha256"], r"^[0-9a-f]{64}$")
                self.assertGreater(asset["bytes"], 0)

    def test_reject_moved_or_missing_tag(self):
        remote = c.load(ROOT/"catalogue.json")["mub"]
        ref = "refs/tags/" + remote["tag"]
        with patch.object(c.subprocess, "run") as proc:
            proc.return_value.returncode = 0
            proc.return_value.stdout = "0"*40 + "\t" + ref + "\n"
            with self.assertRaisesRegex(ValueError, "Tag moved"):
                c.pin(remote)
            proc.return_value.stdout += remote["commit"] + "\t" + ref + "^{}\n"
            c.pin(remote)
            proc.return_value.returncode = 2
            with self.assertRaisesRegex(ValueError, "Tag lookup"):
                c.pin(remote)

    def test_bad_hash_or_path(self):
        for name in ("/a", "..", "a/../b", "f\\bad", "out/$name"):
            with self.assertRaises(ValueError):
                c.safe_name(name)
        with tempfile.TemporaryDirectory() as d:
            f = Path(d) / "old"
            f.write_bytes(b"wrong")
            with self.assertRaisesRegex(ValueError, "Digest mismatch"):
                c.transfer("https://example.invalid", f, hashlib.sha256(b"right").hexdigest(), 5)

    def test_p181_needs_all_shards(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            r = c.load(ROOT/"catalogue.json")["arm-p181"]
            (root/"lean-toolchain").write_text("a")
            data = dict(scope="full", proof_commit=r["commit"], toolchain="a",
                        lake_manifest_sha256=r["files"]["lake-manifest.json"], parts=[])
            (root/"p181-manifest.json").write_text(json.dumps(data))
            with self.assertRaisesRegex(ValueError, "shard count"):
                c.validate_manifest("arm-p181", r, root)

    def test_untrusted_axioms(self):
        for text in ("", "'x' depends on axioms: [sorryAx]", "'y' does not depend on any axioms"):
            with self.assertRaises(ValueError):
                check_axioms(text, ["x"])
        check_axioms("'x' depends on axioms: [propext, Classical.choice, Quot.sound]", ["x"])

    def test_matrix_arithmetic(self):
        src = (ROOT / "Certificates/MUB/TaoMinors.lean").read_text()
        triples = [tuple(map(int, t)) for t in re.findall(r"\((\d), (\d), (\d)\)", src)]
        self.assertEqual(triples, list(itertools.combinations(range(6), 3)))
        matrix = [list(map(int, r.split(", "))) for r in re.findall(r"#v\[([012](?:, [012]){5})\]",src)]
        self.assertEqual(len(matrix), 6)
        def add(a,b):
            return a[0]+b[0], a[1]+b[1]
        def sub(a,b):
            return a[0]-b[0], a[1]-b[1]
        def mul(x,y):
            a,b=x
            u,v=y
            return a*u-b*v,a*v+b*u-b*v
        norms=[]
        for r,s in itertools.product(triples, repeat=2):
            a,b,d = [[[(1,0),(0,1),(-1,-1)][matrix[i][j]] for j in s] for i in r]
            def co(i,j):
                return sub(mul(b[i],d[j]),mul(b[j],d[i]))
            x,y=add(sub(mul(a[0],co(1,2)),mul(a[1],co(0,2))),mul(a[2],co(0,1)))
            norms.append(x*x-x*y+y*y)
        self.assertEqual((norms.count(9),norms.count(27)),(360,40))


if __name__ == "__main__":
    unittest.main()
