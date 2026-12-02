from pathlib import Path
import re
from collections import Counter
rows=[
(-1,30,352,2),(1,67,652,2),(-3,74,400,2),(-1,198,48,2),(-1,198,296,2),(-1,255,512,6),
(-1,311,576,-2),(3,323,660,-2),(-2,511,512,-6),(-1,795,4,-2),(1,807,136,-2),(-1,831,128,-6),
(-1,859,132,0),(1,1023,0,-2)]
cycles=[180,364,472,527,699,867,983,1047,1187,1403,1487,1560,1708,1908,1984,2145,2261,2317,2489,2670,2778,2818,3190,3266,3354,3502,3789,3861,4001]
valid=eval(re.search(r': List CyclePair := (.*)',Path('CertificateData.lean').read_text())[1])
old={}
for i in range(17):
 p=Path(f'CertRow{i}.lean');s=p.read_text();m=re.search(r'theorem left\d+ : leftMask (\d+) (\d+) = (-?\d+)',s)
 old[tuple(map(int,m.groups()[:2]))]=i
li=lambda xs:'['+','.join(str(x).replace(' ','') for x in xs)+']'
used=[];pos=[];neg=[];weighted=Counter()
for k,(m,o,d,l) in enumerate(rows):
 ts=[]
 for a,j in valid:
  for b,h in valid:
   if a|b !=o|d or d&(a&b)!=d:continue
   s=(a&b)^d
   if s&j==s and s&h==s:ts.append((s,j,h))
 assert all(c!=h for s,c,h in ts)
 if (o,d) in old:
  i=old[o,d];mod=f'CertRow{i}';data=f'rowData{i}';left=f'left{i}';right=f'right{i}'
 else:
  i=k;mod=f'LinearCertRow{i}';data=f'linearData{i}';left=f'linearLeft{i}';right=f'linearRight{i}'
  Path(mod+'.lean').write_text(f'''module
public import CertificateData
@[expose] public section
namespace Wagner
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def {data} : List SignTriple := {li(ts)}
theorem {left} : leftMask {o} {d} = {l} := by decide +kernel
theorem {right} : rowTriples {o} {d} = {data} := by
  unfold rowTriples
  rw [validData_correct]
  decide +kernel
end Wagner
''')
 used.append((m,o,d,l,mod,data,left,right))
 weighted.update({t:m*c for t,c in Counter(ts).items()})
 (pos if m>0 else neg).append((abs(m),data))
assert not any(weighted.values())
assert sum(m*l for m,o,d,l in rows)==-4
s='module\n'+''.join('public import '+r[4]+'\n' for r in used)+'''\n@[expose] public section
namespace Wagner
set_option maxRecDepth 100000
set_option maxHeartbeats 0

'''
s+='def posLinearTriples : List SignTriple := '+' ++ '.join(data for m,data in pos for _ in range(m))+'\n'
s+='def negLinearTriples : List SignTriple := '+' ++ '.join(data for m,data in neg for _ in range(m))+'\n'
s+='theorem linear_triplets_cancel : posLinearTriples.Perm negLinearTriples := by decide +kernel\n\n'
s+='end Wagner\n'
Path('LinearCertData.lean').write_text(s)
Path('linear-rows.tsv').write_text('\n'.join('\t'.join(map(str,r)) for r in used)+'\n')
print('total lhs -4, weighted ordered triple counts all zero, positive/negative data',pos,neg)
