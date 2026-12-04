#!/usr/bin/env python3
"""Ordinary-kernel serial compile; stop on first failure or guard.
Invoke only with the sole compiler lane allocated by the coordinator."""
import hashlib,os,pathlib,subprocess,sys
ROOT=pathlib.Path(__file__).resolve().parent
PIN=ROOT.parent
obj=pathlib.Path(os.environ.get('FPI_OBJECTS',str(ROOT/'objects')))
logs=pathlib.Path(os.environ.get('FPI_LOGS',str(ROOT/'logs')))
mods=PIN.joinpath('SOURCE-ORDER.txt').read_text().split()
if '--fresh' in sys.argv:
    mods=PIN.joinpath('ORIGINAL-SOURCE-ORDER.txt').read_text().split()+mods
    os.environ['FPI_ORIGINAL_OBJECTS']=''
if '--start' in sys.argv:
    start=sys.argv[sys.argv.index('--start')+1]
    mods=mods[mods.index(start):]
for m in mods:
    src=ROOT/(m+'.lean')
    if not src.exists():src=PIN/'original-lean'/(m+'.lean')
    h=hashlib.sha256(src.read_bytes()).hexdigest()
    pin=logs/(m+'.good-sha')
    if pin.exists() and pin.read_text().strip()==h and (obj/(m+'.olean')).is_file():
        print('ALREADY GREEN',m,flush=True);continue
    rc=subprocess.call([sys.executable,str(ROOT/'check-one.py'),m])
    if rc:raise SystemExit(rc)
print('ALL STRICT GREEN',len(mods))
