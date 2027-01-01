#!/usr/bin/env python3
"""Independent exact finite diagnostics of the three-type uniform candidate."""
if not __debug__: raise RuntimeError('Assertions required')
from itertools import product,combinations
from functools import lru_cache
from random import Random

def params(a):
 m=len(a); A=sum(a); k=max(a); H=k+1
 p=(H*k+1,H*H,H*(2*k+1)); w=(k,k+1,2*k+1)
 n=(A//2,(m*(2*k+1)-A)//2,(m*H-A)//2)
 s=tuple(H*H*(2*k+1-x)+x for x in a)
 return p,w,n,s

def dot(x,y):return sum(u*v for u,v in zip(x,y))
@lru_cache(None)
def rows(p,s):
 out=[]
 for z in range(s//p[2]+1):
  for y in range((s-p[2]*z)//p[1]+1):
   for x in range((s-p[2]*z-p[1]*y)//p[0]+1): out.append((x,y,z))
 return tuple(out)

localcases=examined=tight=0
for k in range(1,31):
 H=k+1;p=(H*k+1,H*H,H*(2*k+1));w=(k,H,2*k+1)
 assert 0<p[0]<p[1]<p[2]
 for a in range(1,k+1):
  b=H*(2*k+1-a); s=H*b+a; u=(0,2*k+1-a,0);v=(a,0,H-a)
  got=set()
  for x in rows(p,s):
   examined+=1; q=dot(w,x);assert q<=b
   if q==b:got.add(x);tight+=1
  assert got=={u,v},(k,a,got)
  localcases+=1
print('all physical feasible rows:',localcases,'cases',examined,'rows',tight,'tight rows')
rows.cache_clear()

def bipartition(a):
 return not (sum(a)&1) and any(sum(a[i] for i in S)*2==sum(a) for S in combinations(range(len(a)),len(a)//2))

def full_schedule(a):
 if sum(a)&1: return False,0
 p,w,n,s=params(a);m=len(a)
 assert min(n)>0 and dot(w,n)==sum((max(a)+1)*(2*max(a)+1-x) for x in a)
 @lru_cache(None)
 def solve(i,rem):
  if i==m:return rem==(0,0,0)
  for x in rows(p,s[i]):
   if all(u<=v for u,v in zip(x,rem)) and solve(i+1,tuple(v-u for u,v in zip(x,rem))):return True
  return False
 ans=solve(0,n)
 return ans,solve.cache_info().currsize

def select_schedule(a):
 if sum(a)&1:return False
 p,w,n,s=params(a);k=max(a);states={(0,0,0)}
 for i,x in enumerate(a):
  cand=((0,2*k+1-x,0),(x,0,k+1-x))
  assert all(dot(p,c)<=s[i] for c in cand)
  states={tuple(q+r for q,r in zip(v,c)) for v in states for c in cand if all(q+r<=bound for q,r,bound in zip(v,c,n))}
 return n in states
rng=Random(27419); cases=[a for m in (2,4) for a in product(range(1,5),repeat=m)]
cases += [tuple(rng.randint(1,7) for _ in range(m)) for m in (2,4,6,8) for _ in range(20)]
counts=[0,0,0]; dpstates=0
for a in cases:
 bp=bipartition(a); out,states=full_schedule(a); dpstates+=states
 assert bp==out==select_schedule(a),a
 counts[0 if bp else 1 if sum(a)%2==0 else 2]+=1
 assert (states==0)==(sum(a)%2==1)
print('full physical schedules',sum(counts[:2]),'YES/even-NO',counts[:2],'DP states',dpstates)
print('odd totals rejected by parity',counts[2])
