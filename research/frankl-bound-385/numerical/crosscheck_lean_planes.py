#!/usr/bin/env python3
from pathlib import Path
import re, json, math
from fractions import Fraction as Q
D=Path(__file__).resolve().parent
data=json.loads((D/'rational-witness.json').read_text())
ends=[]
for e in range(24):
 text=(D.parent/'lean'/f'RecoveredPlaneData{e:02}.lean').read_text()
 def get(name):return next(l.split(':=',1)[1].strip() for l in text.splitlines() if l.startswith('def '+name+':'))
 planes=re.findall('⟨([^⟩]+)⟩',get('planes'+str(e)))
 floors=list(map(int,re.findall(r'-?\d+',get('rowLowers'+str(e)))))
 endpoint=int(get('endpointLower'+str(e)))
 rows=data['endpoints'][str(e)];assert len(rows)==len(planes)==len(floors)==23
 for p,r,f in zip(planes,rows,floors):
  assert [Q(v.replace(' ','').strip('()')) for v in p.split(',')]==list(map(Q,[r['a'],r['b'],*r['p']]))
  assert f==math.ceil(10**15*(Q(r['lower'])-Q(1,2000)))
 assert min(floors)==endpoint
 ends.append(Q(endpoint,10**15))
net=sum(ends)/24-Q(1,10**6)-(Q(1925267403,5*10**8)+Q(1,2))/1250
assert net==Q(15754142490231,8000000000000000)>0
print('PASS: all 552 planes / 4968 parameters / 552 threshold debits / 24 minima. Exact post-debit core surplus:',net)
