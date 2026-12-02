#!/usr/bin/env python3
"""Fresh isolated Lean source replay, exact AST audit, optional official comparator."""
from pathlib import Path
import hashlib, json, os, subprocess as sp, sys, tempfile
root = Path(__file__).resolve().parent

def lake(*args):
    return sp.check_output(["lake", "env", *args], cwd=root, text=True).strip()

for line in (root/"CHECKSUMS.sha256").read_text().splitlines():
    expected, name = line.split("  ", 1)
    assert hashlib.sha256((root/name).read_bytes()).hexdigest() == expected, name
provenance = json.loads((root/"SOURCE_PROVENANCE.json").read_text())
for f, data in provenance["files"].items():
    assert hashlib.sha256((root/f).read_bytes()).hexdigest() == data["package_sha256"], f

lean = lake("which", "lean")
deps = []
for p in lake("printenv", "LEAN_PATH").split(os.pathsep):
    if p:
        q = (root/p).resolve()
        if q != root and q != (root/".lake/build/lib/lean").resolve():
            deps.append(str(q))

def env_for(builddir):
    return dict(os.environ, LEAN_PATH=os.pathsep.join([str(builddir), *deps]))

def build(builddir, module, *, strict=True, emit=True):
    cmd = [lean] + (["-DwarningAsError=true"] if strict else [])
    if emit:
        cmd += ["-o", str(builddir/(module+".olean"))]
    cmd += [module+".lean"]
    result = sp.run(cmd, cwd=root, env=env_for(builddir), stdout=sp.PIPE, stderr=sp.STDOUT)
    if result.returncode:
        sys.stderr.buffer.write(result.stdout)
        raise SystemExit(result.returncode)
    print(f"PASS {module}", flush=True)
    return result.stdout

with tempfile.TemporaryDirectory(prefix="td-annihilation-clean-") as tmp:
    tmp = Path(tmp)
    c = tmp/"challenge"; s = tmp/"solution"
    c.mkdir(); s.mkdir()
    build(c, "Challenge", strict=False)
    cm = build(c, "ProbeChallenge", emit=False)
    order = (root/"BUILD_ORDER.txt").read_text().split()
    assert not any(m in {"Challenge", "ProbeChallenge"} for m in order)
    for m in order:
        out = build(s, m)
        assert b"sorryAx" not in out, m
    assert b"[propext, Classical.choice, Quot.sound]" in out
    sm = build(s, "ProbeSolution", emit=False)
    assert cm == sm, "independent model/statement raw AST probes differ"
    print(out.decode().strip())
    print("RAW MODEL/STATEMENT AST SHA256", hashlib.sha256(sm).hexdigest())
    print("FRESH REPLAY COMPLETE", len(order)+3, "independent build instances")
    if "--compare" in sys.argv:
        targets = """Quot Quot.mk Quot.lift Quot.ind TotalAnnihilation.desormeaux_haynes_henning_conjecture TotalAnnihilation.graffiti299_simple TotalAnnihilation.graffiti298_simple
          propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div
          Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
          String.ofList Char.ofNat List eagerReduce Nat String String.mk Char
          optParam autoParam semiOutParam outParam""".split()
        exp = lake("which", "leanexport")
        for directory, module in [(c, "Challenge"), (s, "Solution")]:
            with (directory/"export.ndjson").open("wb") as out:
                sp.run([exp, module, "--", *targets], cwd=root,
                       env=env_for(directory), stdout=out, check=True)
        sp.run(["lake", "comparator",
                f"--challenge-from-export={c/'export.ndjson'}",
                f"--solution-from-export={s/'export.ndjson'}"], cwd=root, check=True)
