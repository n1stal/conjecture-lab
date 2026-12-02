#!/usr/bin/env python3
"""Fresh replay with independently compiled Challenge and Solution model modules."""
from pathlib import Path
import os, subprocess as sp, tempfile, re, hashlib, sys
root=Path(__file__).resolve().parent
def lake(*args):
 return sp.check_output(["lake","env",*args],cwd=root,text=True).strip()
deps=[]
for p in lake("printenv","LEAN_PATH").split(os.pathsep):
 if p:
  q=(root/p).resolve()
  if q!=root and q!=(root/".lake/build/lib/lean").resolve():
   deps.append(str(q))
lean=lake("which","lean")
local={p.stem:p for p in root.glob("*.lean")}
requirements={m:set(re.findall(r"^public import ([\w.]+)",p.read_text(),re.M)) & set(local) for m,p in local.items()}
def build_isolated(build,targets):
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
 for m in targets:replay(m)
 return completed,logs,env
with tempfile.TemporaryDirectory(prefix="braun-clean-") as b:
 c=Path(b)/"challenge"; c.mkdir()
 s=Path(b)/"solution"; s.mkdir()
 cm,clogs,cenv=build_isolated(c,["Challenge","ProbeChallenge"])
 sm,slogs,senv=build_isolated(s,["Solution","ProbeSolution"])
 assert cm=={"Challenge","ProbeChallenge"}
 assert not (cm & sm)
 assert b"sorryAx" not in slogs["Solution"]
 assert slogs["Solution"].count(b"[propext, Classical.choice, Quot.sound]")==2
 assert clogs["ProbeChallenge"]==slogs["ProbeSolution"]
 sha=hashlib.sha256(slogs["ProbeSolution"]).hexdigest()
 assert sha=="e5837b248189802ca3b0b9314e852154b7d5c0934db21957e9e3a2ab15dd76d9"
 print(slogs["Solution"].decode().strip())
 print("AST SHA256:",sha)
 print("FRESH REPLAY COMPLETE:",len(cm|sm),"unique modules;",len(cm)+len(sm),"build instances")
 if "--compare" in sys.argv:
  targets="""Quot Quot.mk Quot.lift Quot.ind BraunQuestion.braun_question_5_3
   BraunQuestion.braun_question_5_3_interval_closure propext Classical.choice Quot.sound
   Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land
   Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce
   Nat String String.mk Char optParam autoParam semiOutParam outParam""".split()
  exp=lake("which","leanexport")
  for p,mod,env in [(c,"Challenge",cenv),(s,"Solution",senv)]:
   with (p/"export.ndjson").open("wb") as out:
    sp.run([exp,mod,"--",*targets],cwd=root,env=env,stdout=out,check=True)
  sp.run(["lake","comparator",f"--challenge-from-export={c/'export.ndjson'}",f"--solution-from-export={s/'export.ndjson'}"],cwd=root,check=True)
