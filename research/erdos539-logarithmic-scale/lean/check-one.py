#!/usr/bin/env python3
"""Guarded serial strict Lean replay. Invoke only under coordinator's sole compiler lane."""
import hashlib, os, pathlib, subprocess, signal, sys, time
ROOT=pathlib.Path(__file__).resolve().parent
LEAN=pathlib.Path(os.environ['LEAN'])
DEPS=os.environ['MATHLIB_LEAN_PATH']
OBJ=pathlib.Path(os.environ.get('SHARP_OBJECTS',str(ROOT/'objects'))).resolve()
LOG=pathlib.Path(os.environ.get('SHARP_LOGS',str(ROOT/'logs'))).resolve()
START=round(5.5*1024**2); STOP=4*1024**2; MAX=round(2.5*1024**2)
def meminfo():
    return int(next(x.split()[1] for x in pathlib.Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')))
def rss(pid):
    try:return int(next(x.split()[1] for x in pathlib.Path(f'/proc/{pid}/status').read_text().splitlines() if x.startswith('VmRSS:')))
    except (FileNotFoundError,ProcessLookupError,StopIteration):return 0
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
m=sys.argv[1];assert m in ROOT.joinpath('SOURCE-ORDER.txt').read_text().split()
src=ROOT/(m+'.lean')
if meminfo()<START:raise SystemExit(f'GUARD start refused available={meminfo()/1024**2:.3f}GiB')
OBJ.mkdir(exist_ok=True,parents=True);LOG.mkdir(exist_ok=True,parents=True)
env={**os.environ,'PATH':str(LEAN.parent)+':'+os.environ.get('PATH',''),'LEAN_PATH':str(OBJ)+':'+DEPS}
log=LOG/(m+'.log');out=OBJ/(m+'.olean');pin=LOG/(m+'.good-sha')
if pin.exists():pin.unlink()
t=time.monotonic();peak=0;low=0;stop=''
with log.open('w') as f:
    f.write(f'SOURCE SHA256 {sha(src)}\nSTART available={meminfo()/1024**2:.3f}GiB\n');f.flush()
    p=subprocess.Popen(['nice','-n','7',str(LEAN),'-DwarningAsError=true','-j','1','-o',str(out),src.name],cwd=ROOT,env=env,stdout=f,stderr=subprocess.STDOUT,start_new_session=True)
    try:
        while p.poll() is None:
            peak=max(peak,rss(p.pid))
            if peak>MAX:stop=f'RSS {peak/1024**2:.3f}GiB exceeds2.5';break
            low=low+1 if meminfo()<STOP else 0
            if low>=3:stop=f'MemAvailable {meminfo()/1024**2:.3f}GiB below4 sustained';break
            if time.monotonic()-t>420:stop='420s time cap, split if needed';break
            time.sleep(.5)
    finally:
        if p.poll() is None:
            os.killpg(p.pid,signal.SIGTERM)
            try:p.wait(timeout=5)
            except subprocess.TimeoutExpired:os.killpg(p.pid,signal.SIGKILL);p.wait()
    rc=p.returncode
    f.write(f'\nEND code={rc} elapsed={time.monotonic()-t:.2f}s peakRSS={peak/1024**2:.3f}GiB guard={stop or "OK"}\n')
if rc==0 and not stop and out.is_file():
    pin.write_text(sha(src)+'\n')
    print('GREEN',m,sha(src),f'peak={peak/1024**2:.3f}GiB')
else:
    print(log.read_text()[-20000:])
    sys.exit(rc if rc>0 else 1)
