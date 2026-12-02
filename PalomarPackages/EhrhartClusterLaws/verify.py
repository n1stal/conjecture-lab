#!/usr/bin/env python3
"""Replay in a fresh output directory with only pinned dependency oleans."""
from pathlib import Path
import os, subprocess as sp, tempfile, re, hashlib, sys, shutil
root = Path(__file__).resolve().parent
def lake(*args):
    return sp.check_output(["lake", "env", *args], cwd=root, text=True).strip()
deps = []
for p in lake("printenv", "LEAN_PATH").split(os.pathsep):
    if p:
        q = (root / p).resolve()
        if q != root and q != (root / ".lake/build/lib/lean").resolve():
            deps.append(str(q))
lean = lake("which", "lean")
local = {p.stem:p for p in root.glob("*.lean")}
requirements = {m: set(re.findall(r"^public import ([\w.]+)",p.read_text(),re.M)) & set(local)
                for m,p in local.items()}
with tempfile.TemporaryDirectory() as b:
    build = Path(b)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(build),*deps]))
    completed = set(); logs = {}
    def replay(m):
        if m in completed: return
        for req in sorted(requirements[m]): replay(req)
        cmd = [lean] + (["-DwarningAsError=true"] if m != "Challenge" else []) + [
            "-o", str(build / (m + ".olean")), str(local[m].relative_to(root))]
        p = sp.run(cmd, cwd=root, env=env, stdout=sp.PIPE, stderr=sp.STDOUT)
        if p.returncode:
            sys.stderr.buffer.write(p.stdout); sys.exit(p.returncode)
        logs[m]=p.stdout; completed.add(m)
        print(f"{len(completed):02d} {m}", flush=True)
    for m in ["Solution","Challenge","ProbeChallenge","ProbeSolution"]: replay(m)
    assert b"sorryAx" not in logs["Solution"]
    assert b"[propext, Classical.choice, Quot.sound]" in logs["Solution"]
    assert logs["ProbeChallenge"] == logs["ProbeSolution"], "AST probes differ"
    sha = hashlib.sha256(logs["ProbeSolution"]).hexdigest()
    assert sha == "68caab8bd96b3984dfa7ced4d73012258818e7a1100c5ede40eccc3a27335b2e"
    print(logs["Solution"].decode().strip()); print("AST SHA-256:",sha)
