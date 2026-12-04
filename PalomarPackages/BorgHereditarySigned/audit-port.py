#!/usr/bin/env python3
"""Static byte-level port audit, not a Lean verifier."""
import hashlib, json, pathlib,re,sys
w=pathlib.Path(__file__).resolve().parent
b=pathlib.Path(sys.argv[1]) if len(sys.argv)>1 else pathlib.Path(
    '/workspace/shared/borg-cross-20261204/borg-grouped-verified-v3')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
m=json.loads((b/'MANIFEST.json').read_text())
for p,h in m['files'].items():assert sha(b/p)==h,p
mods=[s.removeprefix('BorgProof/') for s in (w/'modules.txt').read_text().splitlines() if s.startswith('BorgProof/')]
assert len(mods)==14 and len(set(mods))==14
eta=[]
for mod in mods:
 old=(b/'lean'/(mod+'.lean')).read_text()
 new=(w/'BorgProof'/(mod+'.lean')).read_text()
 prefix,sep,body=new.partition('\n\n@[expose] public section\n\n')
 assert sep and prefix.startswith('module\n\npublic import ')
 imports=prefix.split('\n\n',1)[1].splitlines()
 imp=[]
 for l in imports:
  assert l.startswith('public import '),l
  q=l.removeprefix('public import ')
  if q.startswith('BorgProof.'):
   q=q.removeprefix('BorgProof.')
   assert q in mods[:mods.index(mod)],(mod,q)
   eta.append((mod,q))
  imp.append('import '+q)
 assert '\n'.join(imp)+'\n\n'+body==old,mod
 assert not re.search(r'\b(sorry|admit|native_decide|axiom)\b',body),mod
 print('EXACT LEGACY BODY',mod,sha(b/'lean'/(mod+'.lean')))
t=(w/'RAW-STATEMENT.txt').read_text()
c=(w/'Challenge.lean').read_text();s=(w/'Solution.lean').read_text()
assert c.count(t)==s.count(t)==1
ch=[x for x in c.splitlines() if x.startswith('public import ')]
assert ch and all(x.startswith('public import Mathlib.') for x in ch)
assert c.count('by sorry')==1 and not re.search(r'\b(sorry|admit|native_decide|axiom)\b',s)
j=json.loads((w/'comparator.json').read_text())
assert j['theorem_names']==['BorgRegistry.palomar_main_result']
assert j['permitted_axioms']==['propext','Classical.choice','Quot.sound']
assert j['enable_nanoda']
assert not list(w.rglob('*.olean'))
print('RAW STATEMENT BYTE EQUALITY PASS',hashlib.sha256(t.encode()).hexdigest())
print('CHALLENGE INDEPENDENT IMPORTS PASS',len(ch))
print('LOCAL TOPOLOGICAL IMPORT ORDER PASS',len(eta))
print('ORIGINAL MANIFEST',sha(b/'MANIFEST.json'),'all',len(m['files']),'items PASS')
print('COMPARATOR JSON STATIC PASS; no Lean or comparator was executed for this port.')
