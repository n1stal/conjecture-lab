#!/usr/bin/env python3
"""Static import-prefix/source and duplicated raw statement audit only."""
from pathlib import Path
import hashlib,json,re,sys
p=Path(sys.argv[1]) if len(sys.argv)>1 else Path('/workspace/shared/inner-interference-20261204/inner-verified-v4')
w=Path(__file__).resolve().parent
sha=lambda q:hashlib.sha256(q.read_bytes()).hexdigest()
m=json.loads((p/'MANIFEST.json').read_text())
for k,h in m['files'].items():assert sha(p/k)==h,k
mods=[x.removeprefix('InnerProof/') for x in (w/'modules.txt').read_text().splitlines() if x.startswith('InnerProof/')]
assert len(mods)==7
e=0
for n in mods:
 s=(w/'InnerProof'/f'{n}.lean').read_text()
 def rev(mt):
  global e
  d=mt[1]; assert d in mods[:mods.index(n)],(n,d);e+=1
  return 'public import '+d
 old=re.sub(r'(?m)^public import InnerProof\.(\w+)$',rev,s)
 assert old==(p/'lean'/f'{n}.lean').read_text(),n
 assert not re.search(r'\b(sorry|admit|native_decide)\b',s)
 print('UNCHANGED STRICT BODY',n,sha(p/'lean'/f'{n}.lean'))
assert e==6
t=(w/'RAW-STATEMENT.txt').read_text()
raw=(p/'lean/InnerRaw.lean').read_text().split('theorem appendixB_raw_counterexample :',1)[1].split(':= by',1)[0]
assert t=='theorem palomar_main_result :'+raw+':=\n'
c=(w/'Challenge.lean').read_text();s=(w/'Solution.lean').read_text()
assert c.count(t)==s.count(t)==1
assert c.count('by sorry')==1 and not re.search(r'\b(sorry|admit|native_decide)\b',s)
imports=re.findall(r'(?m)^public import (\S+)',c)
assert imports and all(x.startswith('Mathlib.') for x in imports)
assert not list(w.rglob('*.olean'))
j=json.loads((w/'comparator.json').read_text());assert j['theorem_names']==['InnerRegistry.palomar_main_result'] and j['enable_nanoda']
print('RAW SOURCE TYPE IDENTICAL TO STRICT ENDPOINT and both wrapper copies',sha(w/'RAW-STATEMENT.txt'))
print('EXACT 7 module bodies, 6 local edges; independent Challenge',len(imports),'Mathlib imports')
print('Original strict archive manifest',sha(p/'MANIFEST.json'),'all',len(m['files']),'items PASS')
print('No compiler/comparator was run for this port.')
