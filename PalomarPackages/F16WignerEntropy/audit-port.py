#!/usr/bin/env python3
"""Static exact audit only. No compiler or comparator launched."""
from pathlib import Path
import hashlib,tarfile,re,json,sys
w=Path(__file__).resolve().parent
archive=Path(sys.argv[1]) if len(sys.argv)>1 else Path('/workspace/shared/f16-wigner-entropy-strengthened-FULL-STRICT-20261204.tar.gz')
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(archive.read_bytes())=='f98e2a3d391beb7f968d7174a54b0a27c558080ae05363c191b5103ea9c9d837'
with tarfile.open(archive,'r:gz') as t:
 names={x.name.removeprefix('./'):x for x in t.getmembers()}
 read=lambda n:t.extractfile(names[n]).read()
 mods=read('lean/MODULES.txt').decode().splitlines()
 assert len(mods)==30
 for manifest,prefix in [('lean/SOURCE-SHA256.txt','lean/'),('PACKET-SHA256.txt','')]:
  for line in read(manifest).decode().splitlines():
   h,n=line.split();assert sha(read(prefix+n.removeprefix('./')))==h,n
 edges=[]
 for m in mods:
  s=(w/'F16Proof'/f'{m}.lean').read_text()
  def unprefix(mt):
   d=mt[1];assert d in mods[:mods.index(m)],(m,d);edges.append((m,d))
   return 'public import '+d
  old=re.sub(r'(?m)^public import F16Proof\.(\w+)$',unprefix,s)
  assert old.encode()==read('lean/'+m+'.lean'),m
  assert not re.search(r'\b(sorry|admit|native_decide)\b',s),m
  print('EXACT STRICT BODY',m,sha(old.encode()))
 for name in ['paper/paper.tex','paper/paper.pdf','INDEPENDENT-SEMANTIC-AUDIT-20261204.md',
              'INDEPENDENT-MATHEMATICAL-AUDIT.md','INDEPENDENT-STRONG-SEMANTIC-AUDIT-20261204.md','fresh-strengthened-20261204.log','verify_constants.py','exact-constants.log']:
  assert (w/Path(name).name).read_bytes()==read(name),name
 print('Original verified source+paper hashes and archive bytes PASS')
 print(len(mods),'original modules;',len(edges),'local import edges preserved')
raw=(w/'RAW-STATEMENT.txt').read_text()
c=(w/'Challenge.lean').read_text();s=(w/'Solution.lean').read_text()
assert c.count(raw)==s.count(raw)==1
assert c.count('by sorry')==1 and not re.search(r'\b(sorry|admit|native_decide)\b',s)
imports=re.findall(r'(?m)^public import (\S+)',c)
assert imports and all(x.startswith('Mathlib.') for x in imports)
assert 'F16.' not in raw and 'F16Proof' not in raw
assert '1/960' in raw and '(2-α)/4000' in raw and 'Real.rpow (W r) α' in raw and '∫⁻ r' in raw and 'HasSum weight 1' in raw
assert not list(w.rglob('*.olean'))
j=json.loads((w/'comparator.json').read_text())
assert j['theorem_names']==['F16Registry.palomar_main_result'] and j['definition_names']==[] and j['enable_nanoda']
print('Independent raw type byte-identical, only Mathlib imports;',len(imports),'direct imports')
print('RAW-STATEMENT SHA256',sha(raw.encode()))
print('No compiler/comparator was run on this port.')
