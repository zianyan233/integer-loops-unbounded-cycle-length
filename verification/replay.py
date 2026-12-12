#!/usr/bin/env python3
"""Cold-compile the project module in a temporary directory, checking every axiom report."""
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

if not __debug__:
    raise SystemExit("Run without Python optimization.")
ROOT = Path(__file__).resolve().parents[1] / "lean"
PIN = "0df444a360eaa60ab8c11dca51a86af692955474"
src = (ROOT/"ShortestLoop.lean").read_text()
assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b",src)
assert "version 4.33.1" in subprocess.check_output(["lean","--version"],text=True)
manifest = json.loads((ROOT/"lake-manifest.json").read_text())
assert [x["rev"] for x in manifest["packages"] if x["name"]=="mathlib"] == [PIN]
expected = re.findall(r"^#print axioms (\S+)",src,re.M)
assert len(set(expected)) == len(expected) == 36
with tempfile.TemporaryDirectory() as t:
    deps = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    deps = [p for p in deps if not (Path(p)/"ShortestLoop.olean").exists()]
    assert any((Path(p)/"Mathlib").is_dir() for p in deps)
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join([t]+deps))
    r = subprocess.run(["lean","-DwarningAsError=true","-o",t+"/ShortestLoop.olean","ShortestLoop.lean"],
                       cwd=ROOT,env=env,text=True,capture_output=True)
    if r.returncode or r.stderr:
        raise SystemExit(r.stdout + r.stderr)
    found = []
    for line in r.stdout.splitlines():
        row = re.fullmatch(r"'(\S+)' depends on axioms: \[(.*)\]",line)
        assert row and set(row[2].split(", ")) <= {"propext","Classical.choice","Quot.sound"},line
        found.append(row[1])
    assert found == expected
    print("Lean 4.33.1; Mathlib",PIN)
    print(r.stdout,end="")
    print("PASS 36 declarations; only standard axioms")
