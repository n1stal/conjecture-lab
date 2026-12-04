#!/usr/bin/env python3
"""Static exact audit only; no compiler or comparator launched."""
from pathlib import Path
import hashlib,tarfile,re,json,sys
w=Path(__file__).resolve().parent
archive=Path(sys.argv[1]) if len(sys.argv)>1 else Path('/workspace/shared/a38-qsp-newton-FULL-STRICT-20261204.tar.gz')
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(archive.read_bytes())=='58d3090653d749c77d68ee1edb30e2552af6346aab366cc35c106381353d16c6'
with tarfile.open(archive,'r:gz') as t:
 names={x.name.removeprefix('./'):x for x in t.getmembers()}
 read=lambda n:t.extractfile(names[n]).read()
 mods=read('lean/MODULES.txt').decode().splitlines()
 assert len(mods)==13
 for manifest,prefix in [('lean/SOURCE-SHA256.txt','lean/'),('PACKET-SHA256.txt','')]:
  for line in read(manifest).decode().splitlines():
   h,n=line.split();assert sha(read(prefix+n.removeprefix('./')))==h,n
 edges=[]
 for m in mods:
  s=(w/'A38Proof'/f'{m}.lean').read_text()
  def unprefix(mt):
   d=mt[1];assert d in mods[:mods.index(m)],(m,d);edges.append((m,d))
   return 'public import '+d
  old=re.sub(r'(?m)^public import A38Proof\.(\w+)$',unprefix,s)
  assert old.encode()==read('lean/'+m+'.lean'),m
  assert not re.search(r'\b(sorry|admit|native_decide)\b',s),m
  print('EXACT STRICT BODY',m,sha(old.encode()))
 for name in ['paper/paper.tex','paper/paper.pdf','INDEPENDENT-MATH-AUDIT-IDP.md',
              'INDEPENDENT-FINAL-AUDIT-IDP.md','INDEPENDENT-SEMANTIC-AUDIT-APPT.md','fresh-replay-20261204.log']:
  assert (w/Path(name).name).read_bytes()==read(name),name
 print('Original verified source+paper hashes and archive bytes PASS')
 print(len(mods),'original modules;',len(edges),'local import edges preserved')
raw=(w/'RAW-STATEMENT.txt').read_text().rstrip('\n')
c=(w/'Challenge.lean').read_text();s=(w/'Solution.lean').read_text()
assert c.count(raw)==s.count(raw)==1
assert c.count('by sorry')==1 and not re.search(r'\b(sorry|admit|native_decide)\b',s)
imports=re.findall(r'(?m)^public import (\S+)',c)
assert imports and all(x.startswith('Mathlib.') for x in imports)
assert 'A38.' not in raw and 'A38Proof' not in raw
for term in ['Nat.rec','Matrix (Fin 2) (Fin 2) ℂ','(V θ φ)ᵀ','Polynomial.Chebyshev.T','HasFDerivAt','fderiv ℝ F','synth (H φ) θ = g θ φ','g (Real.pi/4)','f.natDegree = 2*m']:
 assert term in raw,term
assert not list(w.rglob('*.olean'))
j=json.loads((w/'comparator.json').read_text())
assert j['theorem_names']==['A38Registry.palomar_main_result'] and j['definition_names']==[] and j['enable_nanoda']
print('Independent raw type byte-identical, only Mathlib imports;',len(imports),'direct imports')
print('RAW-STATEMENT SHA256',sha(raw.encode()))
print('No compiler/comparator was run on this port.')
