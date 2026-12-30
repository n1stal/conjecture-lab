import hashlib
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import ZZ
cells=[(i,j) for i in range(10) for j in range(10) if not(i<4 and j<4)]
verts=sorted({(i+a,j+b) for i,j in cells for a,b in [(0,0),(1,0),(1,1),(0,1)]})
mass=[4,2,1,2]; stiffness=[4,-1,-2,-1]
for v in [43,44]:
 B=[[0 for x in verts] for z in verts]
 for i,j in cells:
  p=[verts.index((i+dx,j+dy)) for dx,dy in [(0,0),(1,0),(1,1),(0,1)]]
  for a in range(4):
   for b in range(4):
    d=(b-a)%4; B[p[a]][p[b]] += v*mass[d]-600*stiffness[d]
 C=DomainMatrix.from_list(B, ZZ).charpoly()
 def var(x):
  nz=[c>0 for c in x if c]
  return sum(a!=b for a,b in zip(nz,nz[1:]))
 print(v,len(C)-1,var(C), var([c*(-1)**n for n,c in enumerate(C)]), int(C[-1]!=0), hashlib.sha256((','.join(map(str,C))).encode()).hexdigest())
