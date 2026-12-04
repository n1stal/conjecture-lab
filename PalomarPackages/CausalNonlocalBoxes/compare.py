#!/usr/bin/env python3
"""Compare separately exported Challenge/Solution. Uses Lake's official sandbox.
Set CAUSAL_OBJECT_DIR to a completed replay.py directory, and LEAN_DEPS_PATH to the
pinned dependency-only libraries; workspace-specific paths are not assumed."""
import hashlib, os, pathlib, shutil, signal, subprocess, sys, time
P=pathlib.Path(__file__).resolve().parent
D=pathlib.Path(os.environ['CAUSAL_OBJECT_DIR']); deps=os.environ['LEAN_DEPS_PATH']
T=('Quot Quot.mk Quot.lift Quot.ind CausalBoxRegistry.common_fixed_order_modular CausalBoxRegistry.common_fixed_order_monodromy CausalBoxRegistry.common_fixed_order_finite_suffices CausalBoxRegistry.finite_crossed_denominator CausalBoxRegistry.adaptive_three_PR propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam').split()
def mem():
    return next((int(s.split()[1])//1024 for s in pathlib.Path('/proc/meminfo').read_text().splitlines() if s.startswith('MemAvailable:')),0)
def wait(cmd,env,h,tag):
    minStart=int(os.environ.get('CAUSAL_START_MIB',0));minRun=int(os.environ.get('CAUSAL_STOP_MIB',0))
    if minStart and mem()<minStart: raise SystemExit('Not enough memory to start '+tag)
    p=subprocess.Popen(cmd,cwd=P,env=env,stdout=h,start_new_session=True)
    t=time.monotonic()
    try:
        while p.poll() is None:
            if minRun and mem()<minRun: raise RuntimeError('Memory guard stopped '+tag)
            if time.monotonic()-t>240: raise RuntimeError('Time guard stopped '+tag)
            time.sleep(.2)
    finally:
        if p.poll() is None: os.killpg(p.pid,signal.SIGTERM);p.wait()
    return p.returncode
for mod,sub in [('Challenge','challenge'),('Solution','proof')]:
    target=D/(mod+'.ndjson')
    with target.open('wb') as h:
        res=wait([shutil.which('leanexport'),mod,'--',*T],dict(os.environ,LEAN_PATH=str(D/sub)+os.pathsep+deps),h,mod)
        if res:sys.exit(res)
    sha=hashlib.sha256()
    with target.open('rb') as h:
        for buf in iter(lambda:h.read(1<<20),b''):sha.update(buf)
    print(mod,'full canonical targets export SHA256',sha.hexdigest(),'bytes',target.stat().st_size,flush=True)
sys.exit(wait([shutil.which('lake'),'comparator','--config','comparator.json','--challenge-from-export',str(D/'Challenge.ndjson'),'--solution-from-export',str(D/'Solution.ndjson')],os.environ,None,'lake comparator'))
