#!/usr/bin/env python3
"""Fresh, serial replay from the repository root: lake env python3 verify.py."""
import hashlib, os, shutil, subprocess, tempfile
from pathlib import Path
root = Path(__file__).resolve().parent
lean = shutil.which("lean")
if not lean:
    raise SystemExit("lean not found; use lake env python3 verify.py")
version = subprocess.check_output([lean, "--version"], text=True)
if not version.startswith("Lean (version 4.36.0,"):
    raise SystemExit("Unexpected Lean version: " + version.strip())
print(version.strip(), flush=True)
modules = "FRRising FRStaircase FRDownset FRTrim FRWeight FRQuantitative FRAsymptotic FRPaper FRZero FRCheck".split()
receipt = {row.split()[0]: row.split()[1] for row in (root/"receipts/STRICT-RECEIPTS.log").read_text().splitlines()}
with tempfile.TemporaryDirectory(prefix="critical-weight-") as out:
    env = dict(os.environ)
    env["LEAN_PATH"] = out + os.pathsep + env.get("LEAN_PATH", "")
    for module in modules:
        src = root/"lean"/(module + ".lean")
        if hashlib.sha256(src.read_bytes()).hexdigest() != receipt[module]:
            raise SystemExit("Source hash mismatch: " + module)
        result = subprocess.run([lean, "-DwarningAsError=true", "-o", str(Path(out)/(module + ".olean")), src.name], cwd=src.parent, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            raise SystemExit(result.stdout or ("Failed: " + module))
        if result.stdout.strip() != (root/"receipts"/(module + ".log")).read_text().strip():
            raise SystemExit("Report mismatch for " + module + "\n" + result.stdout)
        print("PASS " + module, flush=True)
    print(result.stdout.strip(), flush=True)
