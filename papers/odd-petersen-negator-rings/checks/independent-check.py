import json, ast, itertools, collections
from pathlib import Path
w=json.loads(Path('witness-k5.json').read_text())
N=w['n']; E=[tuple(e) for e in w['edges']]
# Independent Petersen reconstruction (original labels, no copied block edge list).
P={tuple(sorted((j,(j+1)%5))) for j in range(5)}
P|={tuple(sorted((j,j+5))) for j in range(5)}
P|={tuple(sorted((5+j,5+(j+2)%5))) for j in range(5)}
remain=[2,3,5,6,7,8,9]; idx={x:i for i,x in enumerate(remain)}
B=[tuple(sorted((idx[u],idx[v]))) for u,v in P if u in idx and v in idx]
# derive input/output port sets from removed endpoints, match order by local indices
I=sorted(idx[v] for v in remain if tuple(sorted((1,v))) in P)
O=sorted(idx[v] for v in remain if tuple(sorted((4,v))) in P)
assert I==[0,3] and O==[1,6]
G=set()
for k in range(5):
 for a,b in B:G.add(tuple(sorted((7*k+a,7*k+b))))
 for a,b in zip(O,I):G.add(tuple(sorted((7*k+a,7*((k+1)%5)+b))))
assert N==35 and len(E)==len(set(E))==50 and G==set(E)
A=[set() for _ in range(N)]
for u,v in E:A[u].add(v);A[v].add(u)
D=collections.Counter(map(len,A)); assert D=={2:5,3:30}
assert [i for i in range(N) if len(A[i])==2]==w['degree2']
assert not any(A[u]&A[v] for u,v in E)
# Every witness is a full proper coloring of G except the named deleted edge,
# tested by pairwise conflict rather than the supplied incidence checker.
pairs=[(i,j) for i in range(len(E)) for j in range(i) if set(E[i])&set(E[j])]
W=w['deletion_coloring_arrays']; assert {ast.literal_eval(k) for k in W}==G
sc=0
for k,C in W.items():
 assert len(C)==50 and [i for i,x in enumerate(C) if x is None]==[E.index(ast.literal_eval(k))]
 assert set(C)-{None}=={'0','1','2'}
 for i,j in pairs:
  if C[i] is not None and C[j] is not None:
   assert C[i]!=C[j];sc+=1
# Exact independent line-graph DSATUR; color-name symmetry reduces first choice.
adj=[set() for _ in E]
for i,j in pairs:adj[i].add(j);adj[j].add(i)
calls=0
C=[-1]*len(E)
def dfs(rem):
 global calls
 calls+=1
 if not rem:return True
 def forbidden(i):return {C[j] for j in adj[i] if C[j]>=0}
 i=max(rem,key=lambda j:(len(forbidden(j)),len(adj[j]),-j));bad=forbidden(i)
 for c in range(3):
  if c in bad:continue
  C[i]=c
  if dfs(rem-{i}):return True
  C[i]=-1
 return False
C[0]=0
assert not dfs(set(range(len(E)))-{0})
# Union-find independently counts cycles in components after cuts.
cutchecks=0
for r in range(4):
 for cut in itertools.combinations(range(len(E)),r):
  S=set(cut);p=list(range(N))
  def root(x):
   while p[x]!=x:x=p[x]
   return x
  for i,(u,v) in enumerate(E):
   if i not in S:p[root(u)]=root(v)
  V=collections.Counter(root(i) for i in range(N))
  EE=collections.Counter(root(u) for i,(u,v) in enumerate(E) if i not in S)
  assert sum(EE[i]>=v for i,v in V.items())<=1
  cutchecks+=1
# Independent contraction check on original Petersen-minus-middle.
branch1={28,29,32,34};branch2={7,8,10,12}
branches=[{i} for i in range(7)]+[branch1,branch2]
mapping={v:i for i,Bb in enumerate(branches) for v in Bb}
for Bb in branches:
 seen={next(iter(Bb))}
 while (new:=set.union(*(A[x] for x in seen))&Bb)-seen:seen|=new
 assert seen==Bb
actual={tuple(sorted((mapping[u],mapping[v]))) for u,v in E if u in mapping and v in mapping and mapping[u]!=mapping[v]}
idx.update({1:7,4:8})
target={tuple(sorted((idx[u],idx[v]))) for u,v in P if u!=0 and v!=0}
assert actual==target
print('PASS independent reconstructed P-deletion ring, 35 vertices 50 edges',D)
print('50 deletion witness arrays',sc,'pairwise edge-conflict checks, DSATUR nodes',calls,'uncolorable')
print('union-find cuts',cutchecks,'exact P* edges',len(actual))
