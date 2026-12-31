import itertools as it, sympy as sp, numpy as np
def construct(k):
 c=(k-1)**2;t=k*(k-1);N=k+t+c;F=[];E=[];M=np.zeros((c,t),int)
 for i in range(k):
  for r in range(2):
   M[2*i+r,i*(k-1):(i+1)*(k-1)]=1
   M[2*i+r,((i+r+1)%k)*(k-1)+r]=1
 for i in range(k):
  slots=[]
  for j in range(k-1):
   a=i*(k-1)+j;slots += [a]*(k-1-int(M[:,a].sum()))
  assert len(slots)==c-2*k
  for row,p in enumerate(slots,2*k):M[row,p]=1
 assert all(M.sum(axis=0)==k-1) and all(M.sum(axis=1)==k)
 for i in range(k):F.append(tuple([i]+list(range(k+i*(k-1),k+(i+1)*(k-1)))))
 for j in range(t):E.append(tuple([k+j]+[k+t+i for i in np.nonzero(M[:,j])[0]]))
 pats=F+E+[tuple(range(k))]
 A=sp.Matrix([[int(i in s)for i in range(N)]for s in pats]);return F,E,pats,A,A[:-1,k:]
def intbasis(A):return [list(map(int,b*sp.ilcm(*[v.q for v in b]))) for b in A.nullspace()]
for k in range(4,13):
 F,E,pats,A,Ap=construct(k);B=intbasis(A);Bp=intbasis(Ap);N=A.cols
 assert len(B)==N-len(pats) and len(Bp)==N-k-len(pats)+1
 count=0
 for s in F+E:
  pp=[i-k for i in s if i>=k]
  for mask in range(1<<len(pp)):
   chosen=[pp[j]for j in range(len(pp))if mask>>j&1]
   valid=all(sum(b[j] for j in chosen)==0 for b in Bp)
   assert valid==(mask in (0,(1<<len(pp))-1)),(k,s,mask)
   count+=1
 print('k',k,'role count',N,'rank',len(pats),'private rank',len(pats)-1,'locality subsets',count,flush=True)
 if k<=5:
  assert max(abs(v)for b in B for v in b)*k < 2**63
  V=np.array(B,dtype=np.int64).T;good=set();itr=it.combinations_with_replacement(range(N),k);count=0
  while batch:=list(it.islice(itr,10000)):
   sums=V[np.array(batch)].sum(axis=1);good.update(batch[i]for i in np.flatnonzero((sums==0).all(axis=1)));count+=len(batch)
  assert good==set(map(tuple,pats))
  print('  all role multisets',count,'allowed',len(good),flush=True)
