#!/usr/bin/env python3
from pathlib import Path
import tarfile,hashlib,re,json,sys
w=Path(__file__).resolve().parent
p=Path(sys.argv[1]) if len(sys.argv)>1 else Path('/workspace/shared/bell-recovery-20261203/binary-one-pr-classification-FULL-STRICT-20261204.tar.gz')
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(p.read_bytes())=='08c76d2fa083b6e8f3b52b264dd1064995a38166cac4586979343f861f9d6676'
with tarfile.open(p) as t:
 pref='' if 'MODULES.txt' in t.getnames() else next(n[:-len('MODULES.txt')] for n in t.getnames() if n.endswith('/MODULES.txt'))
 read=lambda n:t.extractfile(pref+n).read()
 mods=read('MODULES.txt').decode().splitlines();assert len(mods)==23
 for manifest in ['SOURCE-SHA256.txt','FILE-SHA256.txt']:
  for l in read(manifest).decode().splitlines():
   h,n=l.split();assert sha(read(n))==h,n
 edges=[]
 for m in mods:
  s=(w/'GisinProof'/f'{m}.lean').read_text()
  def unprefix(mt):
   d=mt[1];assert d in mods[:mods.index(m)],(m,d);edges.append((m,d))
   return 'public import '+d
  old=re.sub(r'(?m)^public import GisinProof\.(\w+)$',unprefix,s)
  assert old.encode()==read('lean/'+m+'.lean'),m
  assert not re.search(r'\b(sorry|admit|native_decide)\b',s),m
  print('EXACT STRICT BODY',m,sha(old.encode()))
 for n in ['paper/paper.tex','paper/paper.pdf','VERIFICATION.md','SOURCE-PRIORITY.md','fresh-replay.log','half-frame-certificate.json','verify_half_frame.py']:
  assert (w/Path(n).name).read_bytes()==read(n)
 print('Original source and file manifests PASS, all',len(mods),'modules;',len(edges),'local imports')
r=(w/'RAW-STATEMENT.txt').read_text()
c=(w/'Challenge.lean').read_text();s=(w/'Solution.lean').read_text()
assert c.count(r)==s.count(r)==1
assert c.count('by sorry')==1 and not re.search(r'\b(sorry|admit|native_decide)\b',s)
im=re.findall(r'(?m)^public import (\S+)',c)
assert im and all(i.startswith('Mathlib.') for i in im)
assert not ('AllPartialPR.' in r or 'BinaryOnePR.' in r)
assert not list(w.rglob('*.olean'))
j=json.loads((w/'comparator.json').read_text())
assert j['theorem_names']==['GisinRegistry.palomar_main_result'] and j['definition_names']==[] and j['enable_nanoda']
print('Independent raw type byte-identical, no canonical model constants;',len(im),'Mathlib imports')
print('RAW STATEMENT SHA256',sha(r.encode()))
print('No compiler/comparator run for this port.')
