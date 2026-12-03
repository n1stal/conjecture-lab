#!/usr/bin/env python3
"""Source-only strict Lean replay of the exact manifest import closure."""
import argparse,concurrent.futures,hashlib,json,os,re,subprocess,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parent
ap=argparse.ArgumentParser()
ap.add_argument('--verify-sources',action='store_true',help='validate complete closure, hashes and reachable edge set; exit without using Lean')
ap.add_argument('--src',type=Path,default=ROOT/'lean')
ap.add_argument('--manifest',type=Path,default=ROOT/'SOURCE-MANIFEST.json')
ap.add_argument('--out',type=Path,default=ROOT/'build')
ap.add_argument('--lean',default='lean')
ap.add_argument('--lean-path',default=os.environ.get('LEAN_PATH',''))
ap.add_argument('--jobs',type=int,default=1)
ap.add_argument('--resume',action='store_true',help='reuse objects only when their source and artifact hashes match local strict receipts')
a=ap.parse_args()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
M=json.loads(a.manifest.read_text());mods=M['modules'];target=M['target']
assert target=='RecoveredFinal385' and target in mods
assert a.jobs>=1

files={p.stem:p for p in a.src.glob('*.lean')}
assert set(files)==set(mods),'source tree does not match the exact manifest'
external=set()
deps={}
for m,p in files.items():
 v=mods[m];assert p.stat().st_size==v['bytes'] and sha(p)==v['sha256'],m
 imports=[x for l in p.read_text().splitlines() if l.startswith('import ') for x in l.split()[1:]]
 d=[x for x in imports if x in mods];assert d==v['imports'],(m,d,v['imports'])
 deps[m]=set(d);external.update(x for x in imports if x not in mods)
assert external==set(M['external'])
seen=set();todo=[target]
while todo:
 m=todo.pop()
 if m not in seen:seen.add(m);todo.extend(deps[m])
assert seen==set(mods),'unreachable module in manifest'
if a.verify_sources:
 print('PASS: exact source hashes and reachable local imports:',len(mods),'modules,',sum(map(len,deps.values())),'edges,',len(external),'external imports.')
 sys.exit(0)
version=subprocess.check_output([a.lean,'--version'],text=True).strip()
assert 'version 4.36.0' in version,version

a.out.mkdir(parents=True,exist_ok=True)
if not a.resume and any(a.out.iterdir()):
 raise SystemExit('For an independent cold replay choose an empty --out; use --resume only for previously checked local objects.')
env=os.environ.copy();env['LEAN_PATH']=str(a.out.resolve())+os.pathsep+a.lean_path
allowed={'propext','Classical.choice','Quot.sound'}
def check_log(s):
 assert not re.search(r'(^|\n).*error:',s),s[-3000:]
 for item in re.findall(r'depends on axioms: \[([^\]]*)\]',s):
  assert set(x.strip() for x in item.split(',') if x.strip())<=allowed,item
final_expected="'FranklRecovery.Final.union_closed_frequency_gt_385' depends on axioms: [propext, Classical.choice, Quot.sound]"
def receipt_ok(m):
 op=a.out/(m+'.olean');lg=a.out/(m+'.log');rc=a.out/(m+'.receipt.json')
 if not (op.is_file() and lg.is_file() and rc.is_file()):return False
 try:
  r=json.loads(rc.read_text());check_log(lg.read_text())
  return r=={'source_sha256':mods[m]['sha256'],'object_sha256':sha(op),'log_sha256':sha(lg),'lean_version':version} and (m!=target or final_expected in lg.read_text())
 except Exception:return False
done={m for m in mods if a.resume and receipt_ok(m)}
# A dependent can be reused only when its local prerequisites are reused too.
while any(not deps[m]<=done for m in done):
 done={m for m in done if deps[m]<=done}
def run(m):
 op=a.out/(m+'.olean');lg=a.out/(m+'.log');rc=a.out/(m+'.receipt.json')
 assert deps[m]<=done
 # Compile one module from its exact source against the local verified import path.
 cmd=[a.lean,'-DwarningAsError=true','-o',str(op.resolve()),str(files[m].resolve())]
 start=time.monotonic()
 p=subprocess.run(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
 lg.write_text(p.stdout)
 if p.returncode:return (m,False,p.stdout[-5000:],time.monotonic()-start)
 check_log(p.stdout)
 if m==target:assert final_expected in p.stdout,p.stdout
 assert op.is_file() and op.stat().st_size
 rc.write_text(json.dumps({'source_sha256':mods[m]['sha256'],'object_sha256':sha(op),'log_sha256':sha(lg),'lean_version':version},sort_keys=True)+'\n')
 return (m,True,p.stdout,time.monotonic()-start)
running={}
print('Verified source manifest:',len(mods),'modules; Lean',version,flush=True)
with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:
 while len(done)<len(mods):
  for m in sorted(set(mods)-done-set(running)):
   if len(running)>=a.jobs:break
   if deps[m]<=done:running[m]=pool.submit(run,m)
  if not running:raise RuntimeError('Unresolved local source dependency cycle')
  fs=concurrent.futures.wait(running.values(),return_when=concurrent.futures.FIRST_COMPLETED).done
  for f in fs:
   m,ok,txt,secs=f.result();del running[m]
   if not ok:raise SystemExit(f'FAILED {m}:\n{txt}')
   done.add(m);print(f'PASS {m} ({len(done)}/{len(mods)}) {secs:.2f}s',flush=True)
print((a.out/(target+'.log')).read_text(),end='')
print('STRICT FULL SOURCE REPLAY COMPLETE',target,flush=True)
