import re,json,os
from pathlib import Path
from gen_mask import *
import gen_mask as G
OUT=Path("mask_release");OUT.mkdir(exist_ok=True)
G.OUT=OUT
cases=json.load(open("reduced/cases.json"))
missing=[x for x in cases if not Path("reduced",x["name"]+".olean").exists()]
for x in missing:
 n=x['n'];c=tuple(x['c']);t=F(x['t'],S)
 data=vec(n,c,t);assert data is not None
 G.exportPacked(n,c,t,data,chunk=8)
 name='Mask'+str(n)+'C'+''.join(map(str,c))
 f=OUT/(name+'.lean')
 s=f.read_text()
 # parse every theorem and separate leaf checks
 a=s.index('theorem ')
 defs=s[:a]
 tail=s[a:]
 chunks=re.split(r'(?=^theorem )',tail,flags=re.M)
 chunks=[q for q in chunks if q]
 # last chunk includes axiom print and end; strip
 last=chunks[-1];last=last.split('#print axioms')[0];chunks[-1]=last
 leaves=[q for q in chunks if ':= by decide +kernel' in q]
 interior=[q for q in chunks if ':= by decide +kernel' not in q]
 dataName=name+'Data'
 (OUT/(dataName+'.lean')).write_text(defs+'end Pancake\n')
 # group 4 leaves, each <=8 rows
 modules=[]
 for k in range(0,len(leaves),4):
  nm=name+'Check'+str(k//4);modules.append(nm)
  src=f'import {dataName}\nnamespace Pancake\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n'+''.join(q.replace('by decide +kernel','rfl') for q in leaves[k:k+4])+'end Pancake\n'
  (OUT/(nm+'.lean')).write_text(src)
 f.write_text(''.join('import '+mod+'\n' for mod in modules)+
              f'import {dataName}\nnamespace Pancake\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n'+''.join(interior)+f'#print axioms verify{name}\nend Pancake\n')
 print(name,len(data),len(leaves),len(modules))
(OUT/'manifest.json').write_text(json.dumps(missing))
