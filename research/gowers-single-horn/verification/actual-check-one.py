#!/usr/bin/env python3
"""One-module resumable strict checker for the new hereditary graph.
DO NOT launch without the parent-assigned sole compile lane.
Only source preparation has occurred; success receipts must be generated
by actual strict Lean runs.
"""
from pathlib import Path
import argparse, hashlib, os, signal, subprocess, sys, time
p=argparse.ArgumentParser()
p.add_argument("module")
p.add_argument("--min-start-gib",type=float,default=5.5)
p.add_argument("--min-live-gib",type=float,default=4.0)
p.add_argument("--max-rss-gib",type=float,default=2.5)
p.add_argument("--timeout",type=float,default=150)
p.add_argument("--out",type=Path,default=Path("/tmp/horn-single-verified"))
a=p.parse_args()
W=Path(__file__).resolve().parent
D=Path("/workspace/shared/pnp-78197")
O=a.out.resolve()
S=W/"lean"/(a.module+".lean")
L=D/"lean-4.36.0-linux/bin/lean"
old=Path("/tmp/eccles-fresh-final-2237")
fr=Path("/tmp/frankl-FR-oleans")
libs=list((D/"repo/lean/.lake/packages").glob("*/.lake/build/lib/lean"))
def available():
    return int(next(x.split()[1] for x in Path("/proc/meminfo").read_text().splitlines()
                    if x.startswith("MemAvailable:")))
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
if not S.is_file():raise SystemExit("No such new module: "+str(S))
if available()<a.min_start_gib*1024**2:raise SystemExit("NO START headroom")
O.mkdir(parents=True,exist_ok=True)
logs=O/"logs";logs.mkdir(exist_ok=True)
out=O/(a.module+".olean")
# Do not overwrite a previous verified artifact: edited source requires
# explicit invalidation/versioned output after checking descendants.
if out.exists():raise SystemExit("Already present: "+str(out))
tmp=O/(a.module+".pending.olean")
tmp.unlink(missing_ok=True)
log=logs/(a.module+".log")
env=dict(os.environ,LEAN_PATH=":".join(map(str,[O,*libs])),
         LEAN_NUM_THREADS="1")
cmd=[str(L),"-j1","-DwarningAsError=true","-DmaxRecDepth=4096",
     "-o",str(tmp),str(S)]
start=time.monotonic();peak=0;low=None;reason=""
print("START",a.module,digest(S),"headroom",available(),flush=True)
with log.open("w") as f:
    r=subprocess.Popen(cmd,cwd=S.parent,env=env,stdout=f,
        stderr=subprocess.STDOUT,start_new_session=True)
    while r.poll() is None:
        try:
            rss=int(next(x.split()[1] for x in Path(f"/proc/{r.pid}/status")
                .read_text().splitlines() if x.startswith("VmRSS:")))
        except (FileNotFoundError,StopIteration):rss=0
        peak=max(peak,rss)
        if available()<a.min_live_gib*1024**2:
            low=low if low is not None else time.monotonic()
        else:low=None
        if low is not None and time.monotonic()-low>3:reason="sustained headroom"
        if peak>a.max_rss_gib*1024**2:reason="RSS"
        if time.monotonic()-start>a.timeout:reason="timeout"
        if reason:
            os.killpg(r.pid,signal.SIGTERM);r.wait();break
        time.sleep(.15)
print("RESULT",r.returncode,reason,round(time.monotonic()-start,3),
    "peakKiB",peak,"availableKiB",available())
print(log.read_text()[-12000:])
if reason or r.returncode or "sorryAx" in log.read_text():
    tmp.unlink(missing_ok=True);sys.exit(75 if reason else 1)
if not tmp.exists(): raise SystemExit("Missing compiled object")
tmp.rename(out)
print("PASS",a.module,digest(out),flush=True)

