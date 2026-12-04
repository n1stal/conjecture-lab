#!/usr/bin/env python3
"""One guarded strict Lean module. No parallel compiler. Actual source hashes."""
import hashlib, os, pathlib, subprocess, signal, sys, time
ROOT=pathlib.Path(__file__).resolve().parent
PIN=pathlib.Path('/workspace/shared/pnp-78197')
LEAN=pathlib.Path(os.environ.get('LEAN',str(PIN/'lean-4.36.0-linux/bin/lean')))
DEPS=os.environ.get('MATHLIB_LEAN_PATH')
if DEPS is None:
    DEPS=':'.join(str(p/'.lake/build/lib/lean') for p in
                  (PIN/'repo/lean/.lake/packages').iterdir() if (p/'.lake/build/lib/lean').is_dir())
if not LEAN.is_file() or not DEPS:
    raise SystemExit('Supply the pinned LEAN executable and dependency-only MATHLIB_LEAN_PATH')

OBJ=pathlib.Path(os.environ.get('BAXTER_OBJECTS',str(ROOT/'objects')))
LOG=pathlib.Path(os.environ.get('BAXTER_LOGS',str(ROOT/'logs')))
START=round(5.5*1024**2)
STOP=4*1024**2
MAX=round(2.5*1024**2)

def meminfo():
    return int(next(x.split()[1] for x in pathlib.Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')))

def rss(pid):
    try:
        return int(next(x.split()[1] for x in pathlib.Path(f'/proc/{pid}/status').read_text().splitlines() if x.startswith('VmRSS:')))
    except (FileNotFoundError,ProcessLookupError,StopIteration):
        return 0

def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()

if len(sys.argv)!=2:
    raise SystemExit('usage: check-one.py module')
module=sys.argv[1]
assert module.replace('_','').isalnum()
src=ROOT/(module+'.lean')
assert src.is_file()
if meminfo()<START:
    raise SystemExit(f'GUARD start refused: available {meminfo()/1024**2:.3f} GiB <5.5')
OBJ.mkdir(exist_ok=True)
LOG.mkdir(exist_ok=True)
env={**os.environ,'PATH':str(LEAN.parent)+':'+os.environ.get('PATH',''),
     'LEAN_PATH':str(OBJ)+':'+DEPS}
log=LOG/(module+'.log')
out=OBJ/(module+'.olean')
pin=LOG/(module+'.good-sha')
if pin.exists(): pin.unlink()
t=time.monotonic()
peak=0; low=0; stop_reason=''
with log.open('w') as f:
    f.write(f'SOURCE SHA256 {sha(src)}\nSTART available {meminfo()/1024**2:.3f} GiB\n')
    f.flush()
    p=subprocess.Popen(['nice','-n','7',str(LEAN),'-DwarningAsError=true','-j','1','-o',str(out),str(src.name)],
                       cwd=ROOT,env=env,stdout=f,stderr=subprocess.STDOUT,start_new_session=True)
    try:
        while p.poll() is None:
            peak=max(peak,rss(p.pid))
            if peak>MAX:
                stop_reason=f'RSS {peak/1024**2:.3f} GiB exceeds2.5'
                break
            low=low+1 if meminfo()<STOP else 0
            if low>=3:
                stop_reason=f'available {meminfo()/1024**2:.3f} GiB below4 sustained'
                break
            if time.monotonic()-t>420:
                stop_reason='420s time cap (split module if needed)'
                break
            time.sleep(.5)
    finally:
        if p.poll() is None:
            os.killpg(p.pid,signal.SIGTERM)
            try:p.wait(timeout=5)
            except subprocess.TimeoutExpired:
                os.killpg(p.pid,signal.SIGKILL);p.wait()
    rc=p.returncode
    peak=max(peak,rss(p.pid))
    f.write(f'\nEND code={rc} elapsed={time.monotonic()-t:.2f}s peakRSS={peak/1024**2:.3f}GiB, guard={stop_reason or "OK"}\n')
if rc==0 and not stop_reason and out.is_file():
    pin.write_text(sha(src)+'\n')
    print('GREEN',module,sha(src),f'peak={peak/1024**2:.3f}GiB')
else:
    print(log.read_text()[-14000:])
    sys.exit(rc if rc>0 else 1)
