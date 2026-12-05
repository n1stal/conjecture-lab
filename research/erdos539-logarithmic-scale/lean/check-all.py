#!/usr/bin/env python3
import hashlib, os, pathlib, subprocess, sys
R=pathlib.Path(__file__).resolve().parent
O=pathlib.Path(os.environ.get('SHARP_OBJECTS',str(R/'objects')))
L=pathlib.Path(os.environ.get('SHARP_LOGS',str(R/'logs')))
mods=R.joinpath('SOURCE-ORDER.txt').read_text().split()
if '--start' in sys.argv:mods=mods[mods.index(sys.argv[sys.argv.index('--start')+1]):]
for m in mods:
    h=hashlib.sha256(R.joinpath(m+'.lean').read_bytes()).hexdigest()
    p=L.joinpath(m+'.good-sha')
    if p.is_file() and p.read_text().strip()==h and O.joinpath(m+'.olean').is_file():
        print('GREEN cached',m,flush=True);continue
    rc=subprocess.call([sys.executable,str(R/'check-one.py'),m])
    if rc:raise SystemExit(rc)
print('ALL STRICT GREEN',len(mods))
