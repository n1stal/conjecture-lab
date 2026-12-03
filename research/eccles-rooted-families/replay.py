#!/usr/bin/env python3
from pathlib import Path
import argparse, hashlib, os, re, shutil, subprocess, tempfile, time, signal
p=argparse.ArgumentParser()
p.add_argument("--lean", default=shutil.which("lean") or "lean")
p.add_argument("--out", type=Path)
p.add_argument("--guard", action="store_true", help="Linux memory guard: start >=5.5 GiB, stop <4 GiB sustained or >2.5 GiB RSS")
a=p.parse_args()
root=Path(__file__).resolve().parent
for line in (root/"SHA256SUMS").read_text().splitlines():
    sha, rel=line.split("  ",1)
    if hashlib.sha256((root/rel).read_bytes()).hexdigest()!=sha:
        raise SystemExit("Hash mismatch: "+rel)
version=subprocess.check_output([a.lean,"--version"],text=True)
if not re.search(r"\b4\.36\.0\b",version):
    raise SystemExit("Wrong Lean version: "+version)
out=(a.out or Path(tempfile.mkdtemp(prefix="eccles-fresh-"))).resolve()
out.mkdir(parents=True,exist_ok=True)
if any(out.iterdir()): raise SystemExit("Output directory must be empty")
logs=out/"logs";logs.mkdir()
env=dict(os.environ,LEAN_PATH=str(out)+os.pathsep+os.environ.get("LEAN_PATH",""),LEAN_NUM_THREADS="1")
mods=(root/"MODULES.txt").read_text().splitlines()
for m in mods:
    print("Checking",m,flush=True)
    cmd=[a.lean,"-j1","-DwarningAsError=true","-o",str(out/(m+".olean")),str(root/"lean"/(m+".lean"))]
    log=logs/(m+".log")
    if a.guard:
        def available():
            return int(next(x.split()[1] for x in Path("/proc/meminfo").read_text().splitlines() if x.startswith("MemAvailable:")))
        if available()<int(5.5*1024**2): raise SystemExit("Memory preflight failed")
        low=None
        with log.open("w") as f:
            r=subprocess.Popen(cmd,cwd=root/"lean",env=env,stdout=f,stderr=subprocess.STDOUT,start_new_session=True)
            while r.poll() is None:
                try: rss=int(next(x.split()[1] for x in Path(f"/proc/{r.pid}/status").read_text().splitlines() if x.startswith("VmRSS:")))
                except (FileNotFoundError,StopIteration): rss=0
                if available()<4*1024**2:
                    low=time.monotonic() if low is None else low
                else: low=None
                if rss>2.5*1024**2 or (low is not None and time.monotonic()-low>3):
                    os.killpg(r.pid,signal.SIGTERM); r.wait()
                    raise SystemExit("Guard stopped unverified module: "+m)
                time.sleep(.15)
        status=r.returncode
        text=log.read_text()
    else:
        r=subprocess.run(cmd,cwd=root/"lean",env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        status=r.returncode
        text=r.stdout
        log.write_text(text)
    if status or "sorryAx" in text:
        raise SystemExit(text+"\nFailed: "+m)
checks={
 "EcclesConj1Counterexample":"EcclesConj1.conjecture_false",
 "EcclesConj1Infinite":"EcclesConj1.amplified_violation_exact",
 "EcclesPolygonLiteralEndpoint":"EcclesDimensionFree.PolygonFinal.original_dimension_free_literal",
}
allowed={"propext","Classical.choice","Quot.sound"}
for mod,thm in checks.items():
    s=(logs/(mod+".log")).read_text()
    m=re.search(r"'"+re.escape(thm)+r"' depends on axioms:\s*\[([^]]*)\]",s)
    if not m or set(x.strip() for x in m.group(1).split(","))!=allowed:
        raise SystemExit("Unexpected axiom report: "+thm+"\n"+s)
    print(thm,"PASS",m.group(1))
print("ALL 18 MODULES PASSED; logs and objects:",out)
