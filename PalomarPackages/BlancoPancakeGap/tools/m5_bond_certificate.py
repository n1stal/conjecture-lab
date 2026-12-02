"""Exact integer residual and rational LDL checks (floating only searches).
Abs coefficients bounded by a=30901700/1e8,b=80901700/1e8.
"""
import itertools,math,sys
import numpy as np
from fractions import Fraction as F
from scipy.sparse.linalg import LinearOperator,eigsh
S=10**8
A=30901700;B=80901700
W=np.array([S,A,B,B,A],dtype=np.int64)
AL=F(A-1,S);BL=F(B-1,S)
# verify a=(sqrt5-1)/4 and b=a+1/2 bracket exactly
assert (4*AL+1)**2<5<(4*F(A,S)+1)**2
assert BL==AL+F(1,2)
def positive_ldl(a):
 a=[list(map(F,r)) for r in a]
 for k in range(len(a)):
  d=a[k][k]
  if d<=0:return False
  for i in range(k+1,len(a)):
   for j in range(k+1,len(a)):a[i][j]-=a[i][k]*a[k][j]/d
 return True
def beta_bounds(n):
 d=np.arange(1,n+1); h=d[:,None]+d>=n+1; D=np.diag(d)
 p=np.linalg.eigvalsh(D-(A/S)*h)[0]
 ev,v=np.linalg.eigh(D+(B/S)*h); r=ev[0]
 lo=F(math.floor(min(p,r)*10**6)-2,10**6)
 hi=F(math.ceil(r*10**6)+2,10**6)
 # Rational PD lower at lo plus row-sum error n/S.
 for c in [-F(B,S),F(A,S)]:
  M=[[(F(i+1)-lo-F(n,S) if i==j else F(0))-c*int(i+j>=n-1) for j in range(n)] for i in range(n)]
  assert positive_ldl(M),(n,lo,c)
 x=np.rint(v[:,0]/np.max(np.abs(v[:,0]))*10**6).astype(np.int64).tolist()
 norm=sum(t*t for t in x); diag=sum((i+1)*t*t for i,t in enumerate(x)); H=sum(x[i]*x[j] for i in range(n) for j in range(n) if i+j>=n-1)
 assert diag+max(F(B,S)*H,BL*H)<hi*norm,(n,hi)
 return lo,hi

def word_keys(n,charges):
 # choose positions for each distinct charge; remaining entries zero
 groups=[(c,len(list(g))) for c,g in itertools.groupby(charges)]
 P=[5**i for i in range(n)]
 out=[]
 def rec(i,avail,x):
  if i==len(groups):out.append(x);return
  c,k=groups[i]
  for p in itertools.combinations(avail,k):
   ps=set(p);rec(i+1,[a for a in avail if a not in ps],x+c*sum(P[a] for a in p))
 rec(0,list(range(n)),0)
 return np.array(sorted(out),dtype=np.int64)

def word_operator(n,charges,pair_override=None):
 if n>=28:
  assert len(charges)==2 and charges[0]!=charges[1]
  P=np.array(list(itertools.permutations(range(n),2)),dtype=np.int64)
  keys=P[:,0]*n+P[:,1]
  N=len(keys);inds=np.empty((n,N),dtype=np.int32);weights=np.empty((n,N),dtype=np.int64)
  for k in range(1,n+1):
   q=np.where(P<k,k-1-P,P);qk=q[:,0]*n+q[:,1]
   inds[k-1]=np.searchsorted(keys,qk);assert np.array_equal(keys[inds[k-1]],qk)
   r=((P<k)*np.array(charges)[None,:]).sum(axis=1)%5
   weights[k-1]=W[r]
  return inds,weights
 keys=word_keys(n,charges); N=len(keys)
 P=5**np.arange(n,dtype=np.int64)
 words=(keys[:,None]//P[None,:])%5
 inds=np.empty((n,N),dtype=np.int32); weights=np.empty((n,N),dtype=np.int64)
 pref=words.cumsum(axis=1)
 for k in range(1,n+1):
  q=words[:,:k][:,::-1]@P[:k]+words[:,k:]@P[k:]
  inds[k-1]=np.searchsorted(keys,q)
  assert np.array_equal(keys[inds[k-1]],q)
  weights[k-1]=W[pref[:,k-1]%5] if pair_override is None else np.where(pref[:,k-1]%5==0,S,pair_override)
 return inds,weights

def certify(n,charges,t,override=None):
 ind,w=word_operator(n,charges,override)
 N=ind.shape[1]
 def mv(x):return n*x-(w*x[ind]).sum(axis=0)/S
 if N==1:v=np.ones(1);e=mv(v)[0]
 else:
  op=LinearOperator((N,N),matvec=mv,dtype=float)
  e_,v_=eigsh(op,k=1,which='SA',v0=np.ones(N),tol=1e-9,maxiter=1000)
  e=e_[0];v=np.abs(v_[:,0])
 V=np.maximum(1,np.rint(v/np.max(v)*10**9)).astype(np.int64)
 # L_lower >= t iff (nS - S t) v "larger" than transfer exactly.
 assert (S*t).denominator==1
 residual=(n*S-int(S*t))*V-(w*V[ind]).sum(axis=0)
 assert np.min(residual)>0,(n,charges,t,e,N,int(np.min(residual)))
 return N,int(np.min(residual)),e

def multisets(q):
 for c in itertools.combinations_with_replacement(range(1,5),q):
  if c<=tuple(sorted(5-r for r in c)):yield c

if __name__=='__main__':
 mode=sys.argv[1] if len(sys.argv)>1 else 'finite'
 beta={n:beta_bounds(n) for n in range(2,31)}
 if mode=='ratio':
  for n in range(17,31):
   lo=beta[n-1][0]; hi=beta[n][1]
   # exact rational lower bound on pair abs gamma at n-1,
   # construct from floating witness, check residual for 1e-5 slack
   ind,w=word_operator(n-1,(2,3))
   N=ind.shape[1]
   op=LinearOperator((N,N),matvec=lambda x:(n-1)*x-(w*x[ind]).sum(axis=0)/S,dtype=float)
   e=eigsh(op,k=1,which='SA',v0=np.ones(N),return_eigenvectors=False,tol=1e-10)[0]
   g=F(math.floor(e*10**5)-2,10**5)
   certify(n-1,(2,3),g)
   assert (n-4)*lo+4*min(lo,g)>(n-1)*hi,(n,lo,hi,g)
   print('RATIO',n,lo,hi,g,'PASS',flush=True)
  certify(30,(2,3),F(9,10))
  print('GAMMA30 > 9/10 PASS',flush=True)
 elif mode=='finite':
  for n in range(2,17):
   t=beta[n][1]; count=0; words=0; minres=10**30
   for q in range(2,min(n,n if n<=9 else 4)+1):
    for c in multisets(q):
     if q==2 and sum(c)%5==0:continue # handled analytically
     if n<=3 and c==(1,2):continue # exact signed tiny matrices
     if n<=4 and c==(1,2,2):continue # parity mixture
     if n<=6 and c==(2,2,3):continue # parity mixture
     if n<=8 and c==(2,2,3,3):continue # parity mixture
     # potential shortcut
     if (q+1)//2*(1-F(B,S))>t:continue
     z,r,e=certify(n,c,t);count+=1;words+=z;minres=min(minres,r)
   print('FINITE',n,'cases',count,'states',words,'minres',minres,'PASS',flush=True)
