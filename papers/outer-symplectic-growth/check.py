"""Non-proof companion: direct finite checks for the width increment estimate.
NumPy with small dense arrays; run python3 -B check.py (without -O).
"""
from math import pi,log
import numpy as np
if not __debug__:raise RuntimeError("Run without -O")

def J(x):
 y=x.copy()
 y[...,0::2]=-x[...,1::2]
 y[...,1::2]=x[...,0::2]
 return y
def example(L):
 N=2*L
 ids=np.arange(N)
 o=np.arange(1,N,2)
 s=pi/N*o
 b=np.sqrt((2/N)/np.tan(s/2))
 q=np.zeros((N,3*N))
 q[:,:N:2]=np.cos(ids[:,None]*s)*b
 q[:,1:N:2]=-np.sin(ids[:,None]*s)*b
 i=ids[1:]
 q[i,N+2*i-2]=np.sqrt(2)
 q[i-1,N+2*i-1]=np.sqrt(2)
 q[0,-2]=1.
 B=np.max(np.linalg.norm(q,axis=1))
 x=np.zeros((N+1,3*N))
 x[0,-2]=2.
 x[1:]=x[0]-np.cumsum(J(q),axis=0)
 m=(x[:-1]+x[1:])/2
 P=-q@J(q).T
 delta=ids[:,None]-ids[None,:]
 assert abs(P-np.sign(delta)*(1+2*(abs(delta)==1))).max()<1e-10
 scores=q@m.T
 S=abs(scores)
 assert abs(np.diag(scores)-(ids+2)).max()<1e-9
 np.fill_diagonal(S,0)
 assert (S.max(axis=0)-(ids+1.5)).max()<1e-9
 assert (np.linalg.norm(m,axis=1)/(4*B)<ids+1.5).all()
 p=J(q)/2*(-1.)**ids[:,None]
 v=J(m)*(-1.)**ids[:,None]
 z=x*(-1.)**np.arange(N+1)[:,None]
 assert np.max(abs(z[:-1]+z[1:]-2*p))<1e-11
 assert np.max(abs(z[:-1]-p+J(v)))<1e-11
 assert np.min(abs(z[:,-2]))>1/(8*B)
 def A(w):return 2*max(np.linalg.norm(w)/(4*B),max(abs(q@w)))
 assert A(x[0])==4 and A(x[-1])>=2*N+2-1e-10
 print('%4d   min gap=%.9f   C=%.6f'%(
           L,min(np.diag(scores)-S.max(axis=0)),
           (A(x[N])-A(x[0]))*log(L)/(L*(B/2)**2)))
 # Independent finite harmonic checks on the even subsequence.
 X=x[::2]
 Q=q[::2]+q[1::2]
 assert np.max(abs(np.diff(X,axis=0)+J(Q)))<1e-11
 a=2*np.maximum(np.linalg.norm(X,axis=1)/(4*B),abs(X@q.T).max(axis=1))
 for X0,Q0,a0,sg in [(X,Q,a,1),(X[::-1],Q[::-1],a[::-1],-1)]:
    for R in (0,1,3,11):
        ind=np.arange(L); d=ind[:,None]-ind[None,:]
        Lm=(d>0)/(R+np.maximum(1,d))
        Hm=Lm-Lm.T
        assert np.linalg.norm(Hm,2)<pi
        rhs=4*B**2/(1+R)-sg*np.sum((Q0@J(Q0).T)*Lm,axis=1)
        assert np.max(Lm@np.diff(a0)-rhs)<1e-8
        avg=sum((a0[L-d]-a0[0])/(R+d) for d in range(1,L+1))
        assert abs(avg-np.sum(Lm@np.diff(a0)))<1e-8
        assert abs(np.sum((Q0@J(Q0).T)*Lm))<=2*pi*B*B*L
for L in (2,3,4,7,13,19,36,71,129,200):example(L)
print("PASS")
