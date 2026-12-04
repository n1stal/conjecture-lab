#!/usr/bin/env python3
"""Strict separate compilation. Usual use: lake env python3 replay.py.
Set CAUSAL_OBJECT_DIR to keep the independent outputs for leanexport. Optional
Linux memory guards CAUSAL_START_MIB/CAUSAL_STOP_MIB are otherwise disabled."""
import os, pathlib, shutil, signal, subprocess, sys, tempfile, time
P=pathlib.Path(__file__).resolve().parent
D=pathlib.Path(os.environ.get('CAUSAL_OBJECT_DIR') or tempfile.mkdtemp(prefix="causal-port-"))
proof=D/'proof'; challenge=D/'challenge'; proof.mkdir(parents=True,exist_ok=True);challenge.mkdir(parents=True,exist_ok=True)
deps=os.environ.get('LEAN_DEPS_PATH',os.environ.get('LEAN_PATH',''))
lean=shutil.which('lean'); assert lean, 'Lean not found'
def mem():
    return next((int(s.split()[1])//1024 for s in pathlib.Path('/proc/meminfo').read_text().splitlines() if s.startswith('MemAvailable:')),0)
def run(cmd,env,tag):
    floor=int(os.environ.get('CAUSAL_START_MIB',0)); stop=int(os.environ.get('CAUSAL_STOP_MIB',0))
    if floor and mem()<floor: raise SystemExit('Stopped before '+tag+': insufficient available RAM')
    t=time.monotonic(); p=subprocess.Popen(cmd,env=env,cwd=P,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,start_new_session=True)
    try:
        while p.poll() is None:
            if stop and mem()<stop: os.killpg(p.pid,signal.SIGTERM);p.wait();raise SystemExit('Memory guard stopped '+tag)
            if time.monotonic()-t>360: os.killpg(p.pid,signal.SIGTERM);p.wait();raise SystemExit('Time guard stopped '+tag)
            time.sleep(.2)
    finally:
        if p.poll() is None: os.killpg(p.pid,signal.SIGTERM);p.wait()
    txt=p.stdout.read(); print(txt,end='',flush=True)
    if p.returncode:raise SystemExit(p.returncode)
    print('PASS',tag,'%.1fs'%(time.monotonic()-t),flush=True)
    return txt
for mod in (P/'modules.txt').read_text().splitlines():
    obj=proof/(mod+'.olean');obj.parent.mkdir(parents=True,exist_ok=True)
    run([lean,'-j','1','-M','2500','-DwarningAsError=true','-o',str(obj),mod+'.lean'],dict(os.environ,LEAN_PATH=str(proof)+os.pathsep+deps),mod)
txt=run([lean,'-o',str(challenge/'Challenge.olean'),'Challenge.lean'],dict(os.environ,LEAN_PATH=deps),'Challenge')
assert txt.count('uses '+chr(96)+'sorry'+chr(96))==5,txt
print('Independent Challenge has exactly five intentional theorem holes. No proof-project path was used. Strict proof has none.',flush=True)
