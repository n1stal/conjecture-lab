#!/usr/bin/env python3
"""Audit exact checked proof distribution; optionally perform independent fresh serial replay."""
from pathlib import Path
import argparse,csv,hashlib,json,os,re,subprocess,sys
R=Path(__file__).resolve().parent
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--audit-only',action='store_true')
p.add_argument('--packages',type=Path)
p.add_argument('--lean',type=Path)
a=p.parse_args()
H=lambda b:hashlib.sha256(b).hexdigest()
def read(m):return (R/m).read_bytes()
def path(base,m,suffix):return base/(m.replace('.','/')+suffix)
for line in read('MANIFEST.sha256').decode().splitlines():
 dg,n=line.split('  ',1);f=(R/n).resolve();assert R in f.parents and f.is_file() and H(f.read_bytes())==dg,n
assert H(read('guard.py'))=='256da0ab9ac376f8f23c35f3e57fbcdb61a6ec854bc8427e958f9ac5aea0237e'
rows=list(csv.DictReader((R/'BUILD-RECORDS.tsv').open(),delimiter='\t'))
order=read('MODULES.txt').decode().splitlines();assert len(order)==114 and [x['module'] for x in rows]==order
expected=json.loads(read('ALL-MODULE-SHA256.json'))
for x in rows:
 m=x['module'];assert x['result']=='0'
 s=path(R/('official-sources' if m.startswith('Mathlib.') else 'source'),m,'.lean')
 assert H(s.read_bytes())==x['SHA256_source']==expected[m]
 j=json.loads(read('raw/'+m+'.json'));b=read('logs/'+m+'.log')
 assert j['row']==list(x.values()) and H(b)==j['full_log_sha256'] and not re.search(rb'error:|sorryAx',b)
names=set(read('ENDPOINTS.txt').decode().splitlines())
assert len(names)==8
axioms=dict((n,v) for n,v in [l.split(': ',1) for l in read('FINAL-AXIOMS.txt').decode().splitlines()])
assert set(axioms)==names and set(axioms.values())=={'propext, Classical.choice, Quot.sound'}
rawpairs=[]
for m in ('AxiomAudit','SecondMaxAxiomAudit'):
 rawpairs+=re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",read('logs/'+m+'.log').decode())
assert dict(rawpairs)==axioms
print('PASS exact distribution: 114 source/record hashes, full raw logs and eight standard-three reports.')
if a.audit_only:sys.exit(0)
assert a.packages and a.lean,'supply --packages and --lean for optional full fresh replay'
P=a.packages.resolve();L=a.lean.resolve()
assert H(L.read_bytes())=='db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
for line in read('PUBLIC-DEPENDENCY-PINS.txt').decode().splitlines():
 pkg,rev=line.split();assert subprocess.check_output(['git','-C',str(P/pkg),'rev-parse','HEAD'],text=True).strip()==rev,pkg
for m in order:
 if m.startswith('Mathlib.'):assert H(path(P/'mathlib',m,'.lean').read_bytes())==expected[m]
assert not (R/'objects').exists(),'use a fresh distribution extraction'
env={**os.environ,'SS_LEAN':str(L),'SS_PACKAGES':str(P)}
subprocess.run([sys.executable,str(R/'prepare_overlay.py')],cwd=R,env=env,check=True)
assert all(not path(R/'objects',m,'.olean').exists() for m in order)
found={}
for m in order:
 q=subprocess.run([sys.executable,str(R/'guard.py'),m],cwd=R,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
 b=(R/'objects'/(m+'.log')).read_text() if (R/'objects'/(m+'.log')).is_file() else ''
 if q.returncode or re.search(r'error:|sorryAx',b):sys.exit(q.stdout+'\n'+b)
 assert path(R/'objects',m,'.olean').is_file() and not path(R/'objects',m,'.olean').is_symlink()
 if m in ('AxiomAudit','SecondMaxAxiomAudit'):
  found.update(re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",b))
 print('PASS '+m,flush=True)
assert found==axioms
print('PASS independent serial 114-module fresh replay and all eight terminal axioms.')
