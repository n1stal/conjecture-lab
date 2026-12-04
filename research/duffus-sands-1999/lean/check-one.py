#!/usr/bin/env python3
"""Guarded, serialized Lean 4.36 replay of one exact project or pinned dependency module."""
import hashlib, os, pathlib, re, signal, subprocess, sys, time
ROOT=pathlib.Path(__file__).resolve().parent
PIN=pathlib.Path(os.environ.get('DUFFUS_PIN','/workspace/shared/pnp-78197'))
LEAN=pathlib.Path(os.environ.get('LEAN',str(PIN/'lean-4.36.0-linux/bin/lean')))
MATHLIB=pathlib.Path(os.environ.get('MATHLIB_SOURCE',str(PIN/'repo/lean/.lake/packages/mathlib')))
DEPS=os.environ.get('MATHLIB_LEAN_PATH')
if not DEPS:
    DEPS=':'.join(str(p/'.lake/build/lib/lean') for p in
        (PIN/'repo/lean/.lake/packages').iterdir() if (p/'.lake/build/lib/lean').is_dir())
OBJ=pathlib.Path(os.environ.get('DUFFUS_OBJECTS',str(ROOT/'objects'))).resolve()
LOG=pathlib.Path(os.environ.get('DUFFUS_LOGS',str(ROOT/'logs'))).resolve()
UPSTREAM={
    'Mathlib.Order.Irreducible':'643a914ee646af7af08906cd4461e38c8b6b78f038711570ca3bc8170f2ff750',
    'Mathlib.Order.Birkhoff':'dfac51c907c1738f41edd998c5fbda8c3e913f9d146405f1cdcd1a195b11b4e1',
}
MODULES=['Mathlib.Order.Irreducible','Mathlib.Order.Birkhoff',
    'DuffusSandsPoset','DuffusSandsCharges','DuffusSandsLattice',
    'DuffusSandsSharpScalar','DuffusSandsLift','DuffusSandsChain','DuffusSandsScore',
    'DuffusSandsSmallChains','DuffusSandsUniqueMin','DuffusSandsOptimal',
    'DuffusSandsLatticeReverse','DuffusSandsSharpLattice']
START=round(5.5*1024**2); STOP=4*1024**2; MAX=round(2.5*1024**2)
def meminfo():
    return int(next(x.split()[1] for x in pathlib.Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')))
def rss(pid):
    try:return int(next(x.split()[1] for x in pathlib.Path(f'/proc/{pid}/status').read_text().splitlines() if x.startswith('VmRSS:')))
    except (FileNotFoundError,ProcessLookupError,StopIteration):return 0
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def overlay_upstream():
    # Lean resolves the package root at its first occurrence on LEAN_PATH.
    # The two new Order objects therefore coexist with an explicit absolute-
    # symlink mirror of the already pinned Mathlib object tree.
    cached=MATHLIB/'.lake/build/lib/lean/Mathlib'
    root=OBJ/'Mathlib'; order=root/'Order'
    order.mkdir(parents=True,exist_ok=True)
    for src in cached.iterdir():
        if src.name=='Order':continue
        dst=root/src.name
        if not dst.exists() and not dst.is_symlink():dst.symlink_to(src.resolve())
    for src in (cached/'Order').iterdir():
        if src.name.startswith(('Irreducible.','Birkhoff.')):continue
        dst=order/src.name
        if not dst.exists() and not dst.is_symlink():dst.symlink_to(src.resolve())

def run(module):
    assert module in MODULES,module
    dep=module in UPSTREAM
    cwd=MATHLIB if dep else ROOT
    rel=pathlib.Path(module.replace('.','/')+'.lean')
    src=cwd/rel
    assert src.is_file(),src
    if dep:
        assert sha(src)==UPSTREAM[module],(module,sha(src))
        overlay_upstream()
    if meminfo()<START: raise SystemExit(f'GUARD start refused: available {meminfo()/1024**2:.3f} GiB <5.5')
    out=OBJ/pathlib.Path(module.replace('.','/')+'.olean')
    out.parent.mkdir(parents=True,exist_ok=True);LOG.mkdir(parents=True,exist_ok=True)
    log=LOG/(module+'.log');pin=LOG/(module+'.good-sha')
    if pin.exists():pin.unlink()
    env={**os.environ,'PATH':str(LEAN.parent)+':'+os.environ.get('PATH',''),'LEAN_PATH':str(OBJ)+':'+DEPS}
    t=time.monotonic();peak=0;low=0;stop_reason=''
    with log.open('w') as f:
        f.write(f'SOURCE SHA256 {sha(src)}\nSTART available {meminfo()/1024**2:.3f} GiB\n');f.flush()
        p=subprocess.Popen(['nice','-n','7',str(LEAN),'-DwarningAsError=true','-j','1','-o',str(out),str(rel)],
            cwd=cwd,env=env,stdout=f,stderr=subprocess.STDOUT,start_new_session=True)
        try:
            while p.poll() is None:
                peak=max(peak,rss(p.pid))
                if peak>MAX:stop_reason=f'RSS {peak/1024**2:.3f} GiB exceeds2.5';break
                low=low+1 if meminfo()<STOP else 0
                if low>=3:stop_reason=f'available {meminfo()/1024**2:.3f} GiB below4 sustained';break
                if time.monotonic()-t>420:stop_reason='420s cap';break
                time.sleep(.5)
        finally:
            if p.poll() is None:
                os.killpg(p.pid,signal.SIGTERM)
                try:p.wait(timeout=5)
                except subprocess.TimeoutExpired:os.killpg(p.pid,signal.SIGKILL);p.wait()
        rc=p.returncode
        f.write(f'\nEND code={rc} elapsed={time.monotonic()-t:.2f}s peakRSS={peak/1024**2:.3f}GiB, guard={stop_reason or "OK"}\n')
    txt=log.read_text()
    axiom_ok=True
    if not dep:
        axioms=re.findall(r'depends on axioms: \[([^\]]*)\]',txt)
        axiom_ok=bool(axioms) and all(set(x.strip() for x in a.split(','))<=
            {'propext','Classical.choice','Quot.sound'} for a in axioms)
    if rc==0 and not stop_reason and out.is_file() and axiom_ok:
        pin.write_text(sha(src)+'\n')
        print('GREEN',module,sha(src),sha(out),f'peak={peak/1024**2:.3f}GiB')
    else:
        print(txt[-18000:]);raise SystemExit(rc if rc>0 else 1)
if len(sys.argv)!=2:raise SystemExit('usage: check-one.py <module|all>')
if sys.argv[1]=='all':
    for module in MODULES:run(module)
else:run(sys.argv[1])
