"""Serial resource-bounded proof check; no downloads."""
import os,pathlib,subprocess,sys,time,fcntl,signal,hashlib
W=pathlib.Path(__file__).resolve().parent
R=W/'source'
L=pathlib.Path(os.environ['SS_LEAN'])
P=pathlib.Path(os.environ['SS_PACKAGES'])
O=W/'objects'
m=sys.argv[1]
assert all(part.replace('_','').isalnum() for part in m.split('.'))
root=P/'mathlib' if m.startswith('Mathlib.') else R
mod=m.replace('.','/')
src=root/(mod+'.lean')
assert src.is_file()
def available():return int(next(k.split()[1] for k in pathlib.Path('/proc/meminfo').read_text().splitlines() if k.startswith('MemAvailable:')))
def rss(pid):
 try:return int(next(k.split()[1] for k in pathlib.Path(f'/proc/{pid}/status').read_text().splitlines() if k.startswith('VmRSS:')))
 except (FileNotFoundError,ProcessLookupError,StopIteration):return 0
with open('/tmp/falgas-ravry-serial.lock','a') as lock:
 fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
 if available()<5.5*1024**2:raise SystemExit('GUARD preflight insufficient: '+str(available()))
 env={**os.environ,'PATH':str(L.parent)+':'+os.getenv('PATH',''),'LEAN_PATH':':'.join(map(str,[O,*P.glob('*/.lake/build/lib/lean')]))}
 out=O/(mod+'.olean'); assert O.resolve() in out.resolve().parents and not out.is_symlink(); out.parent.mkdir(parents=True,exist_ok=True); temp=out.with_name(out.stem+'.candidate.olean')
 log=O/(m+'.log')
 st=time.monotonic(); peak=0; streak=0; err=''
 with open(log,'w') as f:
  p=subprocess.Popen(['nice','-n','7',str(L),'-DwarningAsError=true','-DmaxHeartbeats=12000000','-DmaxRecDepth=16000','-M','2300','-j','1','-o',str(temp),mod+'.lean'],cwd=root,env=env,stdout=f,stderr=subprocess.STDOUT,start_new_session=True)
  try:
   while p.poll() is None:
    peak=max(peak,rss(p.pid)); streak=streak+1 if available()<4*1024**2 else 0
    if peak>2.5*1024**2 or streak>=3 or time.monotonic()-st>420:err='GUARD STOP';break
    time.sleep(.5)
  finally:
   if p.poll() is None:
    os.killpg(p.pid,signal.SIGTERM)
    try:p.wait(5)
    except subprocess.TimeoutExpired:os.killpg(p.pid,signal.SIGKILL);p.wait()
 rc=p.returncode
 print(log.read_text()[-20000:])
 print(m,rc,err,'peakKiB',peak,'elapsed',round(time.monotonic()-st,1),hashlib.sha256(src.read_bytes()).hexdigest())
 if err or rc!=0:sys.exit(1)
 for path in out.parent.glob(out.stem+'.candidate.*'):path.replace(out.parent/(path.name.replace('.candidate.','.')))
