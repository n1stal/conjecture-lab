#!/usr/bin/env python3
"""Verify the shipped source and, optionally, replay in a fresh object tree."""
import argparse, csv, hashlib, json, os, pathlib, re, shutil, subprocess, sys
R=pathlib.Path(__file__).resolve().parent
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--audit-only',action='store_true',help='verify package and receipt hashes without invoking Lean')
p.add_argument('--packages',type=pathlib.Path,help='preinstalled Lake packages, including the pinned mathlib cache')
p.add_argument('--lean',type=pathlib.Path,help='absolute path to the Lean 4 executable')
args=p.parse_args()
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
for line in (R/'MANIFEST.sha256').read_text().splitlines():
 expected,rel=line.split('  ',1); f=(R/rel).resolve()
 if f==R or R not in f.parents or not f.is_file() or sha(f)!=expected:sys.exit('hash mismatch: '+rel)
modules=(R/'MODULES.txt').read_text().splitlines()
rows=list(csv.DictReader((R/'BUILD-RECORDS.tsv').open(),delimiter='\t'))
if [r['module'] for r in rows]!=modules:sys.exit('module manifest does not match the recorded build')
pinned='fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
def is_md(m):return m.startswith('Mathlib.')
def path(base,m,ext):return base.joinpath(*(m.split('.')[:-1]),m.split('.')[-1]+ext)
def source(m,packages):return path(packages/'mathlib' if is_md(m) else R/'source',m,'.lean')
for r in rows:
 if r['result']!='0':sys.exit('unverified module '+r['module'])
 if not is_md(r['module']) and sha(source(r['module'],R))!=r['SHA256_source']:sys.exit('source differs from recorded fresh build: '+r['module'])
# Independently match every exact raw record with the fresh TSV ledger.
for r in rows:
 raw=json.loads((R/'raw'/(r['module']+'.json')).read_text())
 if raw['row']!=list(r.values()):sys.exit('raw/ledger mismatch: '+r['module'])
 if 'error:' in raw['output'] or 'sorryAx' in raw['output']:sys.exit('raw error: '+r['module'])
expected=(R/'ENDPOINTS.txt').read_text().splitlines()
recorded={}
for r in rows:
 raw=json.loads((R/'raw'/(r['module']+'.json')).read_text())
 for name,axs in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",raw['output']):
  recorded[name]={s.strip() for s in axs.split(',') if s.strip()}
standard={'propext','Classical.choice','Quot.sound'}
for ep in expected:
 if recorded.get(ep)!=standard:sys.exit('raw terminal axiom mismatch: '+ep)
 if ep+': propext, Classical.choice, Quot.sound' not in (R/'FINAL-AXIOMS.txt').read_text():sys.exit('axiom receipt mismatch: '+ep)
seal=(R/'SEAL.txt').read_text()
env=json.loads((R/'REPLAY-ENVIRONMENT.json').read_text())
if 'RECEIPT '+sha(R/'BUILD-RECORDS.tsv') not in seal or env['final_raw_record_sha256']!=sha(R/'BUILD-RECORDS.tsv'):sys.exit('fresh seal/ledger mismatch')
print(f'PASS distribution integrity and {len(rows)} checked module receipts.')
if args.audit_only:sys.exit(0)
if (R/'objects').exists():sys.exit('Refusing to reuse objects/. Start with a clean extraction for a fresh check.')
packages=(args.packages or R/'.lake/packages').resolve()
if not packages.is_dir():sys.exit('Missing pinned packages. Install elan, then run lake update and lake exe cache get; or supply --packages.')
git=subprocess.check_output(['git','-C',str(packages/'mathlib'),'rev-parse','HEAD'],text=True).strip()
if git!=pinned:sys.exit('mathlib revision mismatch: '+git)
for pkg in json.loads((R/'lake-manifest.json').read_text())['packages']:
 f=packages/pkg['name']
 if not f.is_dir():sys.exit('missing dependency '+pkg['name'])
 actual=subprocess.check_output(['git','-C',str(f),'rev-parse','HEAD'],text=True).strip()
 if actual!=pkg['rev']:sys.exit('dependency revision mismatch: '+pkg['name'])
lean=str(args.lean or shutil.which('lean') or '')
if not lean:sys.exit('Lean missing: install the lean-toolchain specified in this directory.')
# elan shims choose a toolchain using the current project directory.
ver=subprocess.check_output([lean,'--version'],text=True,cwd=R)
if not re.search(r'version 4\.36\.0\b',ver):sys.exit('unexpected version: '+ver)
# Resolve the shim to the toolchain binary, so calls under mathlib/source use the same version.
if not args.lean and shutil.which('elan'):
 lean=subprocess.check_output(['elan','which','lean'],text=True,cwd=R).strip()
env={**os.environ,'SS_LEAN':lean,'SS_PACKAGES':str(packages)}
for r in rows:
 if sha(source(r['module'],packages))!=r['SHA256_source']:sys.exit('pinned module hash mismatch before build: '+r['module'])
subprocess.run([sys.executable,'prepare_overlay.py'],env=env,cwd=R,check=True)
found={}
for r in rows:
 if shutil.disk_usage(R).free<650*1024**2:sys.exit('DISK GUARD reserve 650 MiB')
 m=r['module']
 q=subprocess.run([sys.executable,'guard.py',m],env=env,cwd=R,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
 if q.returncode or 'sorryAx' in q.stdout or 'error:' in q.stdout:sys.exit('build failed for '+m+'\n'+q.stdout)
 o=path(R/'objects',m,'.olean')
 if o.is_symlink() or not o.is_file():sys.exit('missing fresh object '+m)
 for name,axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",q.stdout):
  ax={s.strip() for s in axioms.split(',') if s.strip()}
  if ax-{'propext','Classical.choice','Quot.sound'}:sys.exit('unexpected axiom at '+name+': '+repr(ax))
  found[name]=ax
 print('PASS',m,flush=True)
expected=(R/'ENDPOINTS.txt').read_text().splitlines()
if not set(expected)<=set(found):sys.exit('missing checked endpoint(s): '+str(set(expected)-set(found)))
print(f'PASS {len(rows)} modules from raw source; all {len(expected)} stated endpoints checked with standard Lean axioms only.')

