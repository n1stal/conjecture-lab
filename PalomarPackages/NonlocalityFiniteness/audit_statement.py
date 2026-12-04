from pathlib import Path
import json,re,hashlib
root=Path('.')
challenge=(root/'Challenge.lean').read_text()
defs=(root/'DichotomyStatement.lean').read_text()
solution=(root/'Solution.lean').read_text()
cfg=json.loads((root/'comparator.json').read_text())
assert challenge.startswith(defs)
assert not re.search(r'^public import (?!Mathlib\.)', challenge,re.M)
assert challenge.count(':= by sorry')==len(cfg['theorem_names'])==4
assert not re.search(r'\b(sorry|admit)\b',solution)
for name in cfg['theorem_names']:
 leaf=name.rsplit('.',1)[-1]
 def sig(s):
  a=s.index('theorem '+leaf+' ')
  b=s.index(':= by',a)
  return s[a:b]
 assert sig(challenge)==sig(solution),leaf
 print('IDENTICAL SIGNATURE',name)
for p in root.glob('*.lean'):
 assert p.read_text().startswith('module\n'),p
 assert len(p.read_text().splitlines())<=10000,p
assert len(challenge.splitlines())<=1000
assert len(challenge.encode())<=102400
print('Definition prefix byte identical, four literal theorem signatures byte identical, module/size scan PASS')
