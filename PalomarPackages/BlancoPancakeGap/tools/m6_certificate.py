from fractions import Fraction as Q
import numpy as np
for n,la in [(2,Q(54,100)),(3,Q(63,100)),(4,Q(70,100)),(5,Q(75,100)),(6,Q(7915,10000))]:
 d=range(1,n+1)
 A=[[Q(i*(i==j))+int(i+j>=n+1)-la*(i==j) for j in d] for i in d]
 for i in range(n):
  assert A[i][i]>0
  for j in range(i+1,n):
   for k in range(i+1,n):
    A[j][k]-=A[j][i]*A[i][k]/A[i][i]
 ps=[(a,b) for b in range(2,n+1) for a in range(1,b)]
 ix={p:i for i,p in enumerate(ps)}
 M=[[Q(n*(i==j)) for j in range(len(ps))] for i in range(len(ps))]
 for i,(a,b) in enumerate(ps):
  for k in range(1,n+1):
   x=k+1-a if a<=k else a;y=k+1-b if b<=k else b
   j=ix[tuple(sorted((x,y)))]
   M[i][j]-=Q(1,2) if a<=k<b else 1
 _,U=np.linalg.eigh(np.array(M,dtype=float))
 v=tuple(int(abs(x)*1000000) for x in U[:,0])
 val=sum(v[i]*v[j]*(M[i][j]-la*(i==j)) for i in range(len(ps)) for j in range(len(ps)))
 assert val<0
 print(n,la,v,val)
