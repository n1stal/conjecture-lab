#!/usr/bin/env python3
"""A guarded single-module verification command. Source draft only until replay passes.

This script is inert unless invoked with the requested module or --all, and was
created for later verification after the shared compiler lane is released.
"""
from pathlib import Path
import argparse, hashlib, json, os, re, signal, subprocess, sys, time
p=argparse.ArgumentParser()
p.add_argument('module',nargs='?')
p.add_argument('--all',action='store_true')
p.add_argument('--lean',type=Path,default=Path('/workspace/shared/pnp-78197/lean-4.36.0-linux/bin/lean'))
p.add_argument('--packages',type=Path,default=Path('/workspace/shared/pnp-78197/repo/lean/.lake/packages'))
p.add_argument('--out',type=Path,required=True)
p.add_argument('--start-gib',type=float,default=5.5)
p.add_argument('--live-gib',type=float,default=4.0)
p.add_argument('--cap-gib',type=float,default=2.5)
p.add_argument('--timeout',type=float,default=360)
a=p.parse_args()
w=Path(__file__).resolve().parent
mods=['BorgCrossDefinitions','BorgCrossWalsh','BorgCrossFrobenius','BorgCrossKernelUpper','BorgCrossPair','BorgCrossTensor','BorgCrossEndpoints','BorgSignedProduct','BorgSignedANOVA','BorgSignedModel','BorgSignedEnergy','BorgSignedStrict','BorgSignedBinary','BorgSignedEndpoints']
if a.all: names=mods
elif a.module in mods: names=[a.module]
else: p.error('supply a known local module or --all')
def av(): return int(next(x.split()[1] for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')))
def sha(q): return hashlib.sha256(q.read_bytes()).hexdigest()
def source(n): return w/'lean'/(n+'.lean')
def dependencies(n): return [i for i in re.findall(r'^import\s+([^\s]+)',source(n).read_text(),re.M) if i in mods]
if subprocess.check_output(['git','-C',str(a.packages/'mathlib'),'rev-parse','HEAD'],text=True).strip()!='fc4f59e577feb1a4956671bc04ac18aaaf8cd842':
    sys.exit('wrong mathlib revision')
lean=a.lean.resolve()
if 'version 4.36.0' not in subprocess.check_output([str(lean),'--version'],text=True):
    sys.exit('wrong Lean version')
o=a.out.resolve(); o.mkdir(parents=True,exist_ok=True)
logs=o/'logs'; logs.mkdir(exist_ok=True)
receipt=o/'RECEIPTS.jsonl'
receipts={}
if receipt.exists():
    for row in receipt.read_text().splitlines():
        row=json.loads(row); receipts[row['module']]=row
libs=sorted(str(Path(x).resolve()) for x in a.packages.glob('*/.lake/build/lib/lean') if x.is_dir())
if not libs:sys.exit('missing pinned prebuilt dependency libraries')
env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(o),*libs]),LEAN_NUM_THREADS='1')
def checked(n):
    row=receipts.get(n)
    obj=o/(n+'.olean');log=logs/(n+'.log')
    return bool(row and obj.exists() and log.exists() and row['source_sha256']==sha(source(n)) and row['object_sha256']==sha(obj) and row['log_sha256']==sha(log) and row['dependency_objects']=={d:sha(o/(d+'.olean')) for d in dependencies(n) if (o/(d+'.olean')).exists()})
for n in names:
    if av()<a.start_gib*1024**2: sys.exit('SAFE PAUSE before '+n)
    for dep in dependencies(n):
        if not checked(dep): sys.exit('missing/stale local dependency '+dep+' of '+n)
    if a.all and checked(n): print('REUSE VERIFIED',n,flush=True); continue
    tmp=o/(n+'.tmp.olean'); obj=o/(n+'.olean'); log=logs/(n+'.log')
    if tmp.exists():sys.exit('unexpected temp object: '+str(tmp))
    print('BEGIN',n,sha(source(n)),flush=True)
    start=time.monotonic(); low=None; why=''; peak=0
    cmd=[str(lean),'-j1','-DwarningAsError=true','-DmaxRecDepth=4096','-o',str(tmp),str(source(n))]
    with log.open('w') as f:
        q=subprocess.Popen(cmd,cwd=w/'lean',env=env,stdout=f,stderr=subprocess.STDOUT,start_new_session=True)
        while q.poll() is None:
            try: rss=int(next(x.split()[1] for x in Path(f'/proc/{q.pid}/status').read_text().splitlines() if x.startswith('VmRSS:')))
            except (FileNotFoundError,StopIteration):rss=0
            peak=max(peak,rss); v=av()
            low=(low if low is not None else time.monotonic()) if v<a.live_gib*1024**2 else None
            if low is not None and time.monotonic()-low>3:why='live headroom'
            if peak>a.cap_gib*1024**2:why='RSS guard'
            if time.monotonic()-start>a.timeout:why='timeout'
            if why:
                os.killpg(q.pid,signal.SIGTERM);q.wait();break
            time.sleep(.15)
    s=log.read_text()
    if q.returncode or why or not tmp.exists() or 'sorryAx' in s or re.search(r'\bwarning:',s):
        print('FAIL',n,'exit',q.returncode,why,'peak',peak,'log',log,flush=True)
        if tmp.exists(): print('unaccepted temp object retained:',tmp,flush=True)
        sys.exit(1)
    if n in ['BorgCrossPair','BorgCrossEndpoints','BorgSignedEndpoints']:
        endpoint_names={
            'BorgCrossPair':['BorgCross.pair_product','BorgCross.intersecting_card_le'],
            'BorgCrossEndpoints':['BorgCross.product_bound','BorgCross.core_tradeoff','BorgCross.sum_bound','BorgCross.borg_conjectures'],
            'BorgSignedEndpoints':['BorgSigned.borg_signed_2007_2009','BorgSigned.Energy.signed_card_le','BorgSigned.Strict.maximum_is_star','BorgSigned.Binary.exceptional_witness']
        }[n]
        for endpoint in endpoint_names:
            pat=r"'?"+re.escape(endpoint)+r"'? depends on axioms: \[([^\]]*)\]"
            match=re.search(pat,s)
            if not match or set(x.strip() for x in match.group(1).split(',') if x.strip())-{'propext','Classical.choice','Quot.sound'}:
                sys.exit('inspect axiom report for '+endpoint+': '+str(log))
    os.replace(tmp,obj)
    row={'module':n,'source_sha256':sha(source(n)),'object_sha256':sha(obj),'log_sha256':sha(log),
         'dependency_objects':{d:sha(o/(d+'.olean')) for d in dependencies(n)},'peak_kib':peak,'wall_s':round(time.monotonic()-start,3)}
    receipts[n]=row
    with receipt.open('a') as f:f.write(json.dumps(row,sort_keys=True)+'\n')
    print('PASS',n,row['wall_s'],row['peak_kib'],row['object_sha256'],flush=True)
if a.all:print('ALL GROUPED BORG SOURCE MODULES STRICT PASS',flush=True)
