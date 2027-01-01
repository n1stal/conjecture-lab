from fractions import Fraction as Q
from math import comb
from itertools import permutations
from functools import lru_cache
import json,sys
if not __debug__: raise RuntimeError('checks require assertions')
def qdist(n,m):return [Q(comb(n-d-1,m-1),comb(n,m)) for d in range(n-m+1)]
def solve(n,m,k):
 q=qdist(n,m); p=q[0]
 F={r:sum(q[1:r+1],Q(0)) for r in range(k+1)}; pol={}
 for t in range(m,0,-1):
  G={0:Q(0)}
  for r in range(1,k+1):
   diff=p*Q(t,m)-(F[r]-F[r-1]); pol[t,r]=diff>=0; G[r]=F[r]+max(Q(0),diff)/t
  assert all(G[r]-G[r-1]>=G[r+1]-G[r] for r in range(1,k))
  F=G
 for r in range(1,k+1):
  flags=[pol[t,r] for t in range(1,m+1)]; assert flags==sorted(flags)
 for t in range(1,m+1):
  flags=[pol[t,r] for r in range(1,k+1)]; assert flags==sorted(flags)
 return F[k],pol
def replay(order,m,k,pol):
 selected=[]; hi=-1
 for t,x in enumerate(order,1):
  if x>hi:
   hi=x;r=k-len(selected)
   if r and (t>m or pol[t,r]):selected.append(x)
 return max(order) in selected
def independent(n,m,k):
 # Ordinal decision tree over a fixed adversarial suffix, no compressed state: at every
 # observation prefix, recursively compute exact maximal count of successful scenarios.
 # Each scenario is an equiprobable ordered sample with deterministic increasing-high suffix.
 rows=[]
 for pre in permutations(range(n),m):
  rem=set(range(n))-set(pre); h=max(pre); order=pre+tuple(sorted(x for x in rem if x>h))+tuple(sorted(x for x in rem if x<h)); rr=tuple(sum(y>x for y in order[:j+1]) for j,x in enumerate(order)); rows.append((order.index(n-1),rr))
 def rec(rows,t,selected):
  if t==n:return sum(i in selected for i,_ in rows)
  buckets={}
  for row in rows:buckets.setdefault(row[1][t],[]).append(row)
  total=0
  for rs in buckets.values():
   a=rec(rs,t+1,selected)
   b=rec(rs,t+1,selected+(t,)) if len(selected)<k else 0
   total+=max(a,b)
  return total
 return Q(rec(rows,0,()),len(rows)),len(rows)
case=0; allperms=0; trees=0; rows=0; asym=[]
for n in range(1,8):
 for m in range(1,n+1):
  for k in range(1,n+1):
   v,pol=solve(n,m,k); assert 0<=v<=1
   seen={}; worst={}
   for order in permutations(range(n)):
    pre=order[:m]; w=replay(order,m,k,pol); seen[pre]=seen.get(pre,True) and w;allperms+=1
   assert Q(sum(seen.values()),len(seen))==v,(n,m,k,v)
   if n<=6:
    vv,rr=independent(n,m,k); assert vv==v,(n,m,k,v,vv); trees+=1;rows+=rr
   case+=1
for n in [10,100,1000]:
 for m in [n//10,n//2,n]:
  for k in [1,2,4,8]:
   v,_=solve(n,m,k);asym.append([n,m,k,float(v)])
with open('check.json','x',encoding='utf-8') as output:
    json.dump({'cases':case,'all_permutations':allperms,'independent_tree_cases':trees,'sample_rows':rows,'values':asym},output,indent=2)
print('PASS',case,allperms,trees,rows)
print('wrote check.json')
