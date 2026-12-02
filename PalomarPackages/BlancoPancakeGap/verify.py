#!/usr/bin/env python3
"""Independent strict source replay; optional full official comparator."""
from pathlib import Path
import os, subprocess as sp, tempfile, re, hashlib, sys, json
root=Path(__file__).resolve().parent
def lake(*args):
 return sp.check_output(["lake","env",*args],cwd=root,text=True).strip()
deps=[]
for p in lake("printenv","LEAN_PATH").split(os.pathsep):
 if p:
  q=(root/p).resolve()
  if q!=root and q!=(root/".lake/build/lib/lean").resolve():deps.append(str(q))
lean=lake("which","lean")
local={p.stem:p for p in root.glob("*.lean")}
requirements={m:set(re.findall(r"^public import ([\w.]+)",p.read_text(),re.M)) & set(local) for m,p in local.items()}
provenance=json.loads((root/"SOURCE_PROVENANCE.json").read_text())
for f,sh in provenance["files"].items():
 assert hashlib.sha256((root/f).read_bytes()).hexdigest()==sh["package_sha256"],f"source hash mismatch: {f}"
def build_isolated(build,roots):
 env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(build),*deps]))
 completed=set(); logs={}
 def replay(m):
  if m in completed:return
  for req in sorted(requirements[m]):replay(req)
  cmd=[lean]+(["-DwarningAsError=true"] if m!="Challenge" else [])+["-o",str(build/(m+".olean")),str(local[m].relative_to(root))]
  p=sp.run(cmd,cwd=root,env=env,stdout=sp.PIPE,stderr=sp.STDOUT)
  if p.returncode:
   sys.stderr.buffer.write(p.stdout);sys.exit(p.returncode)
  logs[m]=p.stdout;completed.add(m)
  print(f"{build.name} {len(completed):03d} {m}",flush=True)
 for m in roots:replay(m)
 return completed,logs,env
with tempfile.TemporaryDirectory(prefix="blanco-clean-") as b:
 challenge=Path(b)/"challenge"; challenge.mkdir()
 solution=Path(b)/"solution"; solution.mkdir()
 cm,clogs,cenv=build_isolated(challenge,["Challenge","ProbeChallenge"])
 sm,slogs,senv=build_isolated(solution,["Solution","ProbeSolution"])
 assert cm=={"PancakePrefix","Challenge","ProbeChallenge"}
 assert cm & sm=={"PancakePrefix"},"unexpected challenge/solution shared modules"
 assert b"sorryAx" not in slogs["Solution"]
 assert b"[propext, Classical.choice, Quot.sound]" in slogs["Solution"]
 assert clogs["ProbeChallenge"]==slogs["ProbeSolution"],"independent raw AST probes differ"
 print(slogs["Solution"].decode().strip())
 print("RAW MODEL / SELECTED STATEMENT AST SHA256:",hashlib.sha256(slogs["ProbeSolution"]).hexdigest())
 print("FRESH REPLAY COMPLETE:",len(cm|sm),"unique modules;",len(cm)+len(sm),"build instances")
 if "--compare" in sys.argv:
  # Complete Lake 4.36 comparator target list (not just the theorem).
  targets="""Quot Quot.mk Quot.lift Quot.ind Pancake.blanco_conjecture_5_1
   propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd
   Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
   String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam""".split()
  exp=lake("which","leanexport")
  for bdir,mod,env in [(challenge,"Challenge",cenv),(solution,"Solution",senv)]:
   with (bdir/"export.ndjson").open("wb") as out:
    sp.run([exp,mod,"--",*targets],cwd=root,env=env,stdout=out,check=True)
  sp.run(["lake","comparator",f"--challenge-from-export={challenge/'export.ndjson'}",f"--solution-from-export={solution/'export.ndjson'}"],cwd=root,check=True)
