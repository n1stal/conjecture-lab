#!/usr/bin/env python3
"""Fresh isolated Lean replay plus exact source model and selected statement audit."""
from pathlib import Path
import hashlib, os, subprocess as sp, sys, tempfile
root = Path(__file__).resolve().parent
def lake(*args):
    return sp.check_output(["lake", "env", *args], cwd=root, text=True).strip()
for line in (root/"CHECKSUMS.sha256").read_text().splitlines():
    expected, name = line.split("  ", 1)
    assert hashlib.sha256((root/name).read_bytes()).hexdigest() == expected, name
lean = lake("which", "lean")
deps = []
for p in lake("printenv","LEAN_PATH").split(os.pathsep):
    if p:
        q = (root/p).resolve()
        if q != root and q != (root/".lake/build/lib/lean").resolve():
            deps.append(str(q))
def build(builddir, module, *, strict=True, emit=True):
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(builddir),*deps]))
    cmd = [lean] + (["-DwarningAsError=true"] if strict else [])
    if emit:
        cmd += ["-o", str(builddir/(module+".olean"))]
    cmd += [module+".lean"]
    p = sp.run(cmd, cwd=root, env=env, stdout=sp.PIPE, stderr=sp.STDOUT)
    if p.returncode:
        sys.stderr.buffer.write(p.stdout)
        raise SystemExit(p.returncode)
    print(f"PASS {module}", flush=True)
    return p.stdout
with tempfile.TemporaryDirectory(prefix="wang-replay-") as tmp:
    tmp = Path(tmp)
    c = tmp/"challenge"; s = tmp/"solution"
    c.mkdir(); s.mkdir()
    build(c, "Challenge", strict=False)
    cm = build(c,"ProbeChallenge",emit=False)
    order = (root/"BUILD_ORDER.txt").read_text().split()
    for m in order:
        out=build(s,m)
        assert b"sorryAx" not in out, m
    assert b"[propext, Classical.choice, Quot.sound]" in out
    sm = build(s,"ProbeSolution",emit=False)
    assert cm == sm, "challenge and solution elaborated expressions differ"
    print(out.decode().strip())
    print("MODEL/STATEMENT AST SHA256",hashlib.sha256(sm).hexdigest())
    print("FRESH STRICT REPLAY COMPLETE",len(order),"proof modules")
