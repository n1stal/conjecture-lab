#!/usr/bin/env python3
"""Exact source-only check of the immutable verified input and literal port."""
from pathlib import Path
import hashlib,tarfile,re,json,sys
w=Path(__file__).resolve().parent
archive=Path(sys.argv[1]) if len(sys.argv)>1 else Path('/workspace/shared/f19-wigner-husimi-FULL-STRICT-20261204.tar.gz')
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(archive.read_bytes())=='028470d39010db773e288562ea2b6b622273d865419c6aa098e942da4d49e655'
with tarfile.open(archive,'r:gz') as t:
 read=lambda n:t.extractfile(n).read()
 mods=read('lean/MODULES.txt').decode().splitlines()
 assert len(mods)==21
 for manifest,prefix in [('lean/SOURCE-SHA256.txt','lean/'),('PACKET-SHA256.txt','')]:
  for line in read(manifest).decode().splitlines():
   h,n=line.split();assert sha(read(prefix+n))==h,n
 edges=[]
 for m in mods:
  s=(w/'F19Proof'/f'{m}.lean').read_text()
  def unprefix(mt):
   d=mt[1];assert d in mods[:mods.index(m)],(m,d);edges.append((m,d))
   return 'public import '+d
  old=re.sub(r'(?m)^public import F19Proof\.(\w+)$',unprefix,s)
  assert old.encode()==read('lean/'+m+'.lean'),m
  assert not re.search(r'\b(sorry|admit|native_decide)\b',s),m
  print('EXACT STRICT BODY',m,sha(old.encode()))
 for name in ['paper/paper.tex','paper/paper.pdf','INDEPENDENT-SEMANTIC-AUDIT-20261204.md',
              'SEPARATED-GAUSSIAN-MECHANISM.md','fresh-replay-20261204.log','verify_scalar.py','verify-scalar.log']:
  assert (w/Path(name).name).read_bytes()==read(name),name
 print('Original verified source+packet hashes and archive bytes PASS')
 print(len(mods),'original modules;',len(edges),'local edges preserved')
raw=(w/'RAW-STATEMENT.txt').read_text()
c=(w/'Challenge.lean').read_text();s=(w/'Solution.lean').read_text()
assert c.count(raw)==s.count(raw)==1
assert c.count('by sorry')==1 and not re.search(r'\b(sorry|admit|native_decide)\b',s)
imports=re.findall(r'(?m)^public import (\S+)',c)
assert imports and all(x.startswith('Mathlib.') for x in imports)
assert 'F19.ExplicitCounterexample' not in raw and 'F19.SharpMultimode' not in raw
assert not list(w.rglob('*.olean'))
j=json.loads((w/'comparator.json').read_text())
assert j['theorem_names']==['F19Registry.palomar_main_result'] and j['definition_names']==[] and j['enable_nanoda']
print('Independent raw type byte-identical, no proof/model imports;',len(imports),'Mathlib imports')
print('RAW-STATEMENT SHA256',sha(raw.encode()))
print('No compiler/comparator was run on this port.')
