#!/usr/bin/env python3
"""Strict guarded serial replay, exact minimal pinned-cache repair only.
Run solely after parent reserves the Lean compiler lane."""
from pathlib import Path
import argparse,hashlib,json,os,re,signal,subprocess,sys,time
p=argparse.ArgumentParser()
p.add_argument('module',nargs='?')
p.add_argument('--all',action='store_true')
p.add_argument('--restore-cache',action='store_true')
p.add_argument('--cache-only',action='store_true')
p.add_argument('--out',type=Path,required=True)
p.add_argument('--source',default='lean')
p.add_argument('--lean',type=Path,default=Path('/workspace/shared/pnp-78197/lean-4.36.0-linux/bin/lean'))
p.add_argument('--packages',type=Path,default=Path('/workspace/shared/pnp-78197/repo/lean/.lake/packages'))
p.add_argument('--start-gib',type=float,default=5.5)
p.add_argument('--live-gib',type=float,default=4.0)
p.add_argument('--cap-gib',type=float,default=2.5)
p.add_argument('--timeout',type=float,default=360)
a=p.parse_args()
P=Path(__file__).resolve().parent
S=(P/a.source).resolve()
mods=['InnerPackets','InnerPartialFourier','InnerWigner','InnerCrossInterference','InnerSigns','InnerCounterexample','InnerRaw']
if a.all: names=mods
elif a.module in mods: names=[a.module]
elif a.cache_only: names=[]
else:p.error('supply --all, --cache-only or one local module')
math=a.packages/'mathlib'; pin='fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
if subprocess.check_output(['git','-C',str(math),'rev-parse','HEAD'],text=True).strip()!=pin:sys.exit('wrong mathlib pin')
lean=a.lean.resolve()
if 'version 4.36.0' not in subprocess.check_output([str(lean),'--version'],text=True):sys.exit('wrong Lean version')
out=a.out.resolve(); out.mkdir(parents=True,exist_ok=True); logs=out/'logs';logs.mkdir(exist_ok=True)
def sha(q):return hashlib.sha256(q.read_bytes()).hexdigest()
def av():return int(next(x.split()[1] for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')))
libs=sorted(str(q.resolve()) for q in a.packages.glob('*/.lake/build/lib/lean') if q.is_dir())
dep_env=dict(os.environ,LEAN_PATH=os.pathsep.join(libs),LEAN_NUM_THREADS='1')
env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(out),*libs]),LEAN_NUM_THREADS='1')
def invoke(tag,src,obj,cwd,env):
    if av()<a.start_gib*1024**2:sys.exit('SAFE PAUSE before '+tag+' available KiB '+str(av()))
    log=logs/(tag.replace('.','_')+'.log')
    print('BEGIN',tag,'source',sha(src),'available KiB',av(),flush=True)
    t=time.monotonic();low=None;why='';peak=0
    cmd=[str(lean),'-j1','-DwarningAsError=true','-DmaxRecDepth=4096','-o',str(obj),str(src)]
    with log.open('w') as f:
        q=subprocess.Popen(cmd,cwd=cwd,env=env,stdout=f,stderr=subprocess.STDOUT,start_new_session=True)
        try:
            while q.poll() is None:
                try:rss=int(next(x.split()[1] for x in Path(f'/proc/{q.pid}/status').read_text().splitlines() if x.startswith('VmRSS:')))
                except (FileNotFoundError,StopIteration):rss=0
                peak=max(peak,rss);v=av()
                low=(low if low is not None else time.monotonic()) if v<a.live_gib*1024**2 else None
                if low is not None and time.monotonic()-low>3:why='sustained live headroom'
                if peak>a.cap_gib*1024**2:why='RSS cap'
                if time.monotonic()-t>a.timeout:why='timeout'
                if why:
                    os.killpg(q.pid,signal.SIGTERM);q.wait();break
                time.sleep(.15)
        finally:
            if q.poll() is None:os.killpg(q.pid,signal.SIGTERM);q.wait()
    text=log.read_text()
    good=not(q.returncode or why or not obj.exists() or 'sorryAx' in text or re.search(r'\bwarning:',text))
    row={'module':tag,'source_sha256':sha(src),'log_sha256':sha(log),'peak_kib':peak,'wall_s':round(time.monotonic()-t,3),'exit':q.returncode,'guard':why}
    print(('PASS' if good else 'FAIL'),tag,row['wall_s'],'peak KiB',peak,why,'log',log,flush=True)
    if not good:print(text[-30000:],flush=True)
    return good,row,text
def restore():
    # Exact topological list from static traversal of the two directly missing imports.
    N=['Mathlib.Analysis.SpecialFunctions.PolynomialExp','Mathlib.Analysis.SpecialFunctions.SmoothTransition','Mathlib.MeasureTheory.Integral.PeakFunction','Mathlib.Analysis.Fourier.Inversion']
    B=math/'.lake/build/lib/lean'
    rec=out/'CACHE-RECEIPTS.jsonl'
    for n in N:
        srel=Path(*n.split('.')).with_suffix('.lean')
        src=math/srel; obj=B/srel.with_suffix('.olean')
        blob=subprocess.check_output(['git','-C',str(math),'show',pin+':'+str(srel)])
        assert blob==src.read_bytes(),'pinned source mismatch '+n
        if obj.exists(): print('REUSE PINNED CACHE',n,sha(obj),flush=True);continue
        obj.parent.mkdir(parents=True,exist_ok=True)
        existing=set(obj.parent.glob(obj.stem+'.*'))
        assert not existing,'unexpected partly existing cache objects '+str(existing)
        good,row,_=invoke(n,src,obj,math,dep_env)
        new=set(obj.parent.glob(obj.stem+'.*'))-existing
        if not good:
            quarantine=out/'cache-failed'/n;quarantine.mkdir(parents=True,exist_ok=True)
            for x in new:
                q=quarantine/x.name
                if q.exists():q=quarantine/(str(time.time_ns())+'-'+x.name)
                os.replace(x,q)
            sys.exit(1)
        row['artifacts']={x.name:sha(x) for x in sorted(new)}
        with rec.open('a') as f:f.write(json.dumps(row,sort_keys=True)+'\n')
        print('RESTORED EXACT PINNED CACHE',n,row['artifacts'],flush=True)
if a.restore_cache or a.cache_only:restore()
if a.cache_only:sys.exit(0)
def source(n):return S/(n+'.lean')
def dependencies(n):return [i for i in re.findall(r'^(?:public\s+)?import\s+(\S+)',source(n).read_text(),re.M) if i in mods]
receipts=out/'RECEIPTS.jsonl'; rr={}
if receipts.exists():
    for l in receipts.read_text().splitlines():r=json.loads(l);rr[r['module']]=r
def checked(n):
    r=rr.get(n);ob=out/(n+'.olean');log=logs/(n+'.log')
    return bool(r and ob.exists() and log.exists() and r['source_sha256']==sha(source(n)) and r['object_sha256']==sha(ob) and r['log_sha256']==sha(log) and all((out/k).exists() and sha(out/k)==h for k,h in r['artifacts'].items()) and r['dependency_objects']=={d:sha(out/(d+'.olean')) for d in dependencies(n) if (out/(d+'.olean')).exists()} and r['dependency_private_objects']=={d:sha(out/(d+'.olean.private')) for d in dependencies(n) if (out/(d+'.olean.private')).exists()})
for n in names:
    for d in dependencies(n):
        if not checked(d):sys.exit('missing/stale '+d+' for '+n)
    if a.all and checked(n):print('REUSE VERIFIED',n,flush=True);continue
    tmp=out/(n+'.tmp.olean');obj=out/(n+'.olean')
    if tmp.exists():sys.exit('unexpected unaccepted local object '+str(tmp))
    good,row,txt=invoke(n,source(n),tmp,S,env)
    if not good:sys.exit(1)
    expected={
      'InnerCounterexample':['InnerInterference.actual_inner_counterexample'],
      'InnerRaw':['InnerInterference.appendixB_raw_counterexample','InnerInterference.W_cross_convolution','InnerInterference.inverseW','InnerInterference.partial_integrable']
    }.get(n,[])
    for k in expected:
      m=re.search(r"'?"+re.escape(k)+r"'? depends on axioms: \[([^\]]*)\]",txt)
      if not m or set(x.strip() for x in m[1].split(',') if x.strip())-{'propext','Classical.choice','Quot.sound'}:sys.exit('incorrect/missing final axiom report '+k)
    # Preserve all module-system .olean.private/.server and IR companions.
    artifacts={}
    for x in sorted(out.glob(n+'.tmp.*')):
        dest=out/(n+'.'+x.name.split(n+'.tmp.',1)[1])
        os.replace(x,dest)
        artifacts[dest.name]=sha(dest)
    row['artifacts']=artifacts
    row['object_sha256']=sha(obj);row['dependency_objects']={d:sha(out/(d+'.olean')) for d in dependencies(n)};row['dependency_private_objects']={d:sha(out/(d+'.olean.private')) for d in dependencies(n)}
    with receipts.open('a') as f:f.write(json.dumps(row,sort_keys=True)+'\n')
    rr[n]=row
    print('ACCEPTED',n,row['object_sha256'],flush=True)
if a.all:print('ALL SEVEN ACTUAL INTEGRAL MODULES STRICT PASS',flush=True)
