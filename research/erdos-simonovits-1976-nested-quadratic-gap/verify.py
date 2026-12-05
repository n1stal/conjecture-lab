#!/usr/bin/env python3
"""Validate the shipped proof evidence, or replay from exact pinned source."""
import argparse, csv, hashlib, json, os, pathlib, re, shutil, subprocess, sys
R=pathlib.Path(__file__).resolve().parent
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--audit-only',action='store_true',help='verify package and raw receipt hashes without invoking Lean')
p.add_argument('--packages',type=pathlib.Path,help='preinstalled Lake packages, including the pinned Mathlib cache')
p.add_argument('--lean',type=pathlib.Path,help='absolute path to the Lean 4 executable')
args=p.parse_args()
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def path(base,m,ext): return base.joinpath(*m.split('.')[:-1],m.split('.')[-1]+ext)
def is_md(m): return m.startswith('Mathlib.')
def bad(output): return re.search(r'(?:warning|error)(?:\([^)]*\))?:|sorryAx|GUARD STOP',output)
std='propext, Classical.choice, Quot.sound'
def axiom_records(output):
 for name,ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",output):
  yield name,', '.join(x.strip() for x in ax.split(',') if x.strip())
for line in (R/'MANIFEST.sha256').read_text().splitlines():
 expected,rel=line.split('  ',1); f=(R/rel).resolve()
 if f==R or R not in f.parents or not f.is_file() or sha(f)!=expected:sys.exit('hash mismatch: '+rel)
modules=(R/'MODULES.txt').read_text().splitlines()
rows=list(csv.DictReader((R/'BUILD-RECORDS.tsv').open(),delimiter='\t'))
if [r['module'] for r in rows]!=modules or len(set(modules))!=len(modules):sys.exit('module order mismatch')
sourcehash=json.loads((R/'ALL-MODULE-SHA256.json').read_text())
if set(sourcehash)!=set(modules):sys.exit('source manifest module mismatch')
official=json.loads((R/'OFFICIAL-ALLOWED.json').read_text())
if set(official)!={m for m in modules if is_md(m)}:sys.exit('official target mismatch')
recorded={}; raw_outputs=[]
for r in rows:
 m=r['module']; ps=path(R/('official-sources' if is_md(m) else 'source'),m,'.lean')
 if r['result']!='0' or sha(ps)!=r['SHA256_source'] or sourcehash[m]!=r['SHA256_source']:sys.exit('source/ledger mismatch: '+m)
 if is_md(m) and official[m]!=r['SHA256_source']:sys.exit('official source hash mismatch: '+m)
 raw=json.loads((R/'raw'/(m+'.json')).read_text())
 if raw['row']!=list(r.values()):sys.exit('raw row mismatch: '+m)
 output=raw['output']; raw_outputs.append(output)
 if bad(output):sys.exit('bad raw receipt: '+m)
 if (R/'full-logs'/(m+'.log')).read_text() not in output:sys.exit('full log mismatch: '+m)
 for name,axioms in axiom_records(output):
  if axioms!=std:sys.exit('unexpected raw axiom closure: '+name)
  if name in recorded:sys.exit('duplicate terminal: '+name)
  recorded[name]=axioms
expected=(R/'ENDPOINTS.txt').read_text().splitlines()
if set(recorded)!=set(expected):sys.exit('raw terminal mismatch')
if set((R/'FINAL-AXIOMS.txt').read_text().splitlines())!={f'{x}: {a}' for x,a in recorded.items()}:sys.exit('axiom summary mismatch')
if '\n'.join(raw_outputs)!=(R/'FRESH-RUN.log').read_text():sys.exit('consolidated run log mismatch')
prov=json.loads((R/'REPLAY-ENVIRONMENT.json').read_text())
if prov['final_raw_record_sha256']!=sha(R/'BUILD-RECORDS.tsv') or prov['actual_target_count']!=len(rows) or prov['fallback_target_oleans']!=0:sys.exit('replay provenance mismatch')
print(f'PASS package integrity, {len(rows)} exact source/raw receipts, all {len(expected)} terminal axiom disclosures.')
if args.audit_only:sys.exit(0)
if (R/'objects').exists():sys.exit('Refusing to reuse objects/. Start with a clean extraction for fresh replay.')
packages=(args.packages or R/'.lake/packages').resolve()
if not packages.is_dir():sys.exit('Missing pinned packages. Install elan, then run lake update and lake exe cache get; or supply --packages.')
pinned='fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
git=subprocess.check_output(['git','-C',str(packages/'mathlib'),'rev-parse','HEAD'],text=True).strip()
if git!=pinned:sys.exit('Mathlib revision mismatch: '+git)
for pkg in json.loads((R/'lake-manifest.json').read_text())['packages']:
 f=packages/pkg['name']
 if not f.is_dir():sys.exit('missing dependency '+pkg['name'])
 actual=subprocess.check_output(['git','-C',str(f),'rev-parse','HEAD'],text=True).strip()
 if actual!=pkg['rev']:sys.exit('dependency revision mismatch: '+pkg['name'])
lean=str(args.lean or shutil.which('lean') or '')
if not lean:sys.exit('Lean missing: install the lean-toolchain specified in this directory.')
ver=subprocess.check_output([lean,'--version'],text=True,cwd=R)
if not re.search(r'version 4\.36\.0\b',ver):sys.exit('unexpected Lean version: '+ver)
if not args.lean and shutil.which('elan'):
 lean=subprocess.check_output(['elan','which','lean'],text=True,cwd=R).strip()
env={**os.environ,'SS_LEAN':lean,'SS_PACKAGES':str(packages)}
for r in rows:
 m=r['module']; ps=path(packages/'mathlib' if is_md(m) else R/'source',m,'.lean')
 if sha(ps)!=r['SHA256_source']:sys.exit('pinned module source differs: '+m)
 if not is_md(m) and any(path(pkg/'.lake/build/lib/lean',m,'.olean').exists() for pkg in packages.iterdir()):sys.exit('project target fallback exists: '+m)
subprocess.run([sys.executable,'prepare_overlay.py'],env=env,cwd=R,check=True)
found={}
for r in rows:
 if shutil.disk_usage(R).free<650*1024**2:sys.exit('DISK GUARD reserve 650 MiB')
 m=r['module']
 q=subprocess.run([sys.executable,'guard.py',m],env=env,cwd=R,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
 if q.returncode or bad(q.stdout):sys.exit('build failed for '+m+'\n'+q.stdout)
 o=path(R/'objects',m,'.olean')
 if o.is_symlink() or not o.is_file():sys.exit('missing fresh object '+m)
 for name,axioms in axiom_records(q.stdout):
  if axioms!=std:sys.exit('unexpected axiom closure: '+name)
  found[name]=axioms
 print('PASS',m,flush=True)
if set(expected)!=set(found):sys.exit('terminal mismatch: '+str(set(expected)^set(found)))
print(f'PASS {len(rows)} modules from exact pinned source; all {len(expected)} stated endpoints checked with standard Lean axioms only.')
