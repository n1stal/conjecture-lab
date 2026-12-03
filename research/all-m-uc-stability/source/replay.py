#!/usr/bin/env python3
"""Fresh, strictly sequential, no-prior-olean replay. Requires Linux memory guard.
This program was prepared for replay; its existence is not a proof receipt."""
import argparse, hashlib, json, os, signal, subprocess, sys, time
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('--lean',type=Path,required=True)
p.add_argument('--packages',type=Path,required=True,help='Pinned Lake packages directory, containing mathlib')
p.add_argument('--out',type=Path,required=True,help='Must not exist; all project imports rebuilt')
p.add_argument('--start-gib',type=float,default=5.5)
p.add_argument('--live-gib',type=float,default=4)
p.add_argument('--cap-gib',type=float,default=2.5)
p.add_argument('--timeout',type=float,default=360)
a=p.parse_args()
w=Path(__file__).resolve().parent; m=json.loads((w/'MANIFEST.json').read_text())
def digest(x):return hashlib.sha256(x.read_bytes()).hexdigest()
def av():return int(next(x.split()[1] for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')))
for x in m['modules']:
  if digest(w/'lean'/(x['module']+'.lean'))!=x['source_sha256']:raise SystemExit('source mismatch: '+x['module'])
git=subprocess.check_output(['git','-C',str(a.packages/'mathlib'),'rev-parse','HEAD'],text=True).strip()
if git!=m['mathlib_commit']:raise SystemExit('mathlib revision mismatch')
ver=subprocess.check_output([str(a.lean.resolve()),'--version'],text=True)
if 'version 4.36.0' not in ver:raise SystemExit('Lean version mismatch: '+ver)
o=a.out.resolve()
o.mkdir(parents=True,exist_ok=False)
logs=o/'logs';logs.mkdir()
libs=sorted(str(z.resolve()) for z in a.packages.glob('*/.lake/build/lib/lean') if z.is_dir())
if not libs:raise SystemExit('missing built pinned package libraries')
env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(o),*libs]),LEAN_NUM_THREADS='1')
for row in m['modules']:
  if av()<a.start_gib*1024**2:raise SystemExit('safe pause before '+row['module'])
  name=row['module'];src=w/'lean'/(name+'.lean');tmp=o/(name+'.tmp.olean');obj=o/(name+'.olean');log=logs/(name+'.log')
  start=time.monotonic();low=None;why='';peak=0
  cmd=[str(a.lean.resolve()),'-j1','-DwarningAsError=true','-DmaxRecDepth=4096','-o',str(tmp),str(src)]
  with log.open('w') as f:
    proc=subprocess.Popen(cmd,cwd=src.parent,env=env,stdout=f,stderr=subprocess.STDOUT,start_new_session=True)
    while proc.poll() is None:
      try:rss=int(next(x.split()[1] for x in Path(f'/proc/{proc.pid}/status').read_text().splitlines() if x.startswith('VmRSS:')))
      except (FileNotFoundError,StopIteration):rss=0
      peak=max(peak,rss);v=av()
      low=(low if low is not None else time.monotonic()) if v<a.live_gib*1024**2 else None
      if low is not None and time.monotonic()-low>3:why='live headroom'
      if peak>a.cap_gib*1024**2:why='RSS'
      if time.monotonic()-start>a.timeout:why='timeout'
      if why:os.killpg(proc.pid,signal.SIGTERM);proc.wait();break
      time.sleep(.15)
  status=(proc.returncode==0 and not why and tmp.exists() and 'sorryAx' not in log.read_text())
  if not status:
    if tmp.exists():tmp.unlink()
    print('FAIL',name,proc.returncode,why,peak,log,flush=True);sys.exit(1)
  tmp.rename(obj);receipt={'module':name,'source_sha256':digest(src),'object_sha256':digest(obj),'log_sha256':digest(log),'peak_kib':peak,'wall_s':round(time.monotonic()-start,3)}
  with (o/'RECEIPTS.jsonl').open('a') as f:f.write(json.dumps(receipt,sort_keys=True)+'\n')
  print('PASS',name,receipt['object_sha256'],flush=True)
final=(logs/'UCSizeFinal.log').read_text()
if 'UCSizeStability.all_cardinality_linear_stability' not in final:raise SystemExit('missing endpoint print')
if '[propext, Classical.choice, Quot.sound]' not in final:raise SystemExit('inspect endpoint axiom report before accepting')
print('FRESH FINAL ALL-CARDINALITY STABILITY PASS',flush=True)
