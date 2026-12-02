from itertools import combinations
from functools import lru_cache
from sys import argv

def run(n,k):
 tau=list(range(n))
 for i in range(k): tau[2*i],tau[2*i+1]=2*i+1,2*i
 E=list(combinations(range(n),2))
 orb={}
 parts=[]
 for a,b in E:
  p=tuple(sorted((tau[a],tau[b])))
  if (a,b) in orb: continue
  j=len(parts);parts.append(sorted(set([(a,b),p])))
  orb[(a,b)]=orb[p]=j
 d=len(parts)
 if d>23:return
 # original groups and quotient orbit tuple groups
 O=[[i] for i in range(n)]
 Q=[[2*i,2*i+1] for i in range(k)]+[[i] for i in range(2*k,n)]
 def coefficients(groups):
  m=len(groups); M=[0]*(1<<d)
  def block_edges(vs):
   return sum(1<<j for j in {orb[tuple(sorted((a,b)))] for a,b in combinations(vs,2)})
  # each special color class allowed if all edges within union of its groups absent, including loops.
  masks=[block_edges([a for i,g in enumerate(groups) if (S>>i)&1 for a in g]) for S in range(1<<m)]
  def rec(i,ordinary,blocks,mask):
   if i==m:
    M[mask]+=1<<(24*(ordinary*(n+1)+len(blocks)))
    return
   rec(i+1,ordinary+1,blocks,mask)
   b=1<<i
   rec(i+1,ordinary,blocks+[b],mask|masks[b])
   for j,old in enumerate(blocks):
    z=old|b
    rec(i+1,ordinary,blocks[:j]+[z]+blocks[j+1:],mask|masks[z])
  rec(0,0,[],0)
  for i in range(d):
   dz=1<<i
   for j in range(0,1<<d,2*dz):
    for l in range(j+dz,j+2*dz): M[l]+=M[l-dz]
  return M
 print('begin',n,k,d,flush=True)
 A=coefficients(O); B=coefficients(Q)
 seen={}
 for j,(a,b) in enumerate(zip(A,B)):
  F=3*a+b; T=a+b
  if F in seen and seen[F][0]!=T:
   jj=seen[F][1]
   L=(1<<d)-1
   print('FOUND',n,k,j,jj,flush=True)
   print('graphA',[e for l,es in enumerate(parts) if ((j^L)>>l)&1 for e in es])
   print('graphB',[e for l,es in enumerate(parts) if ((jj^L)>>l)&1 for e in es])
   def un(x):
    vals=[]
    for i in range((n+1)**2):
     r=x&((1<<24)-1);x>>=24
     if r:vals.append((i//(n+1),i%(n+1),r))
    return vals
   print('A1',un(a),'B1',un(b)); print('A2',un(A[jj]),'B2',un(B[jj])); print('F',un(F))
   return True
  seen[F]=(T,j)
 print('no',n,k,'states',len(seen),flush=True)
 return False

for n in range(3,int(argv[1]) if len(argv)>1 else 9):
 for k in range(n//2,0,-1):
  if run(n,k):raise SystemExit
