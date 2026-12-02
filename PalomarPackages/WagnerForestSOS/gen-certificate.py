import ast,re
from pathlib import Path
from collections import Counter
rows=[]
for l in Path('independent_m8_audit.log').read_text().splitlines():
 m=re.match(r'^\((\d+), (\d+)\) (-?\d+) (\d+) (.*)$',l)
 if not m:continue
 o,d,l0,diag=map(int,m.groups()[:4]);rows.append((o,d,l0,diag,ast.literal_eval(m[5])))
cycles=[180,364,472,527,699,867,983,1047,1187,1403,1487,1560,1708,1908,1984,2145,2261,2317,2489,2670,2778,2818,3190,3266,3354,3502,3789,3861,4001]
valid=[]
for a in range(1024):
 cs=[c for c in cycles if (a|3072)&c==c]
 if len(cs)==1 and cs[0]&3072==3072:valid.append((a,cs[0]))
def li(xs):return '['+','.join(str(x).replace(' ','') for x in xs)+']'
Path('CertificateData.lean').write_text('''module
public import PairBridge

@[expose] public section
namespace Wagner
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def validData : List CyclePair := '''+li(valid)+'''

theorem validData_correct : validMasks=validData := by decide +kernel

end Wagner
''')
for i,(o,d,l0,diag,r) in enumerate(rows):
 triples=[]
 for a,j in valid:
  for b,k in valid:
   if a|b !=o|d or d&(a&b)!=d:continue
   s=(a&b)^d
   if s&j==s and s&k==s:triples.append((s,j,k))
 def ff(m):return int(not any(c&m==c for c in cycles))
 lhs=sum(ff(a|d|1024)*ff((o^a)|d|2048)-ff(a|d)*ff((o^a)|d|3072) for a in range(1024) if a&o==a)
 assert lhs==l0
 assert len(triples)==2*sum(r.values())+diag
 P=Path(f'CertRow{i}.lean')
 P.write_text(f'''module
public import CertificateData

@[expose] public section
namespace Wagner
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rowData{i} : List SignTriple := {li(triples)}

theorem left{i} : leftMask {o} {d} = {l0} := by decide +kernel

theorem right{i} : rowTriples {o} {d} = rowData{i} := by
  unfold rowTriples
  rw [validData_correct]
  decide +kernel

end Wagner
''')
print('valid',len(valid),'rows',len(rows),'total lhs',sum(r[2] for r in rows), 'total terms',sum(r[3]+2*sum(r[4].values()) for r in rows))
