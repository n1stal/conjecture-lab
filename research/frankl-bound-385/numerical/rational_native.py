#!/usr/bin/env python3
"""Independent outward rational intervals for the 25 native .385 features.
Core arithmetic uses integer operations only; ln via atanh plus a proven remainder.
Input data from Peng, https://github.com/Galuisss/frankl-verification, numerical/inputs.json.
No solver or third-party interval library. numpy is used only to serialize signed integers.
See AUDIT.md for mathematical coverage and shared-reference status.
"""
import argparse, json, math, hashlib
from functools import lru_cache
from pathlib import Path
from fractions import Fraction as F
from bisect import bisect_right
import numpy as np
S=1<<88
OUT=10**7
K=25
def ceildiv(a,b): return -((-a)//b)
def cn(a,b=1): return ((a*S)//b,ceildiv(a*S,b))
Z=(0,0); I=(S,S); HALF=cn(1,2)
def add(a,b):return(a[0]+b[0],a[1]+b[1])
def neg(a):return(-a[1],-a[0])
def sub(a,b):return(a[0]-b[1],a[1]-b[0])
def mul(a,b):
    v=(a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1])
    return min(v)//S,ceildiv(max(v),S)
def sq(a):
    v=(a[0]**2,a[1]**2)
    return (0 if a[0]<=0<=a[1] else min(v)//S,ceildiv(max(v),S))
def div(a,b):
    assert b[0]>0, (a,b)
    return mul(a,(S*S//b[1],ceildiv(S*S,b[0])))
def times(a,k):return (a[0]*k,a[1]*k) if k>=0 else (a[1]*k,a[0]*k)
def minI(a,b):return(min(a[0],b[0]),min(a[1],b[1]))
def maxI(a,b):return(max(a[0],b[0]),max(a[1],b[1]))
def clip(a,lo=0,hi=None):
    return(max(lo,a[0]),max(lo,a[1])) if hi is None else (min(hi,max(lo,a[0])),min(hi,max(lo,a[1])))
def meet(a,b):
    c=max(a[0],b[0]),min(a[1],b[1])
    assert c[0]<=c[1],(a,b)
    return c
def sqrt(a):
    assert a[1]>=0,a
    L=math.isqrt(max(0,a[0])*S); H=math.isqrt(a[1]*S)
    return L,H+(H*H!=a[1]*S)
# For y in [1,2] write z=(y-1)/(y+1), 0≤z≤1/3. Evaluate the
# truncated odd series by positive Horner. Tail ≤(9/4)(1/3)^(2K+1).
ATCOEF=[cn(1,2*i+1) for i in range(K)]
TAIL=ceildiv(9*S,4*3**(2*K+1))
def log_reduced(num,den):
    assert den<=num<=2*den and den>0,(num,den)
    zL,zH=cn(num-den,num+den)
    qL=zL*zL//S; qH=ceildiv(zH*zH,S)
    l,h=ATCOEF[-1]
    for l0,h0 in reversed(ATCOEF[:-1]):
        l=l0+qL*l//S;h=h0+ceildiv(qH*h,S)
    return 2*(l*zL//S),2*ceildiv(h*zH,S)+TAIL
LN2=log_reduced(2,1)
@lru_cache(50000)
def logpoint(v):
    assert v>0
    if v==S:return Z
    e=v.bit_length()-S.bit_length()
    n,d=(v,S<<e) if e>=0 else (v<<(-e),S)
    return add(log_reduced(n,d),times(LN2,e))
def ln(a):return(logpoint(a[0])[0],logpoint(a[1])[1])
@lru_cache(50000)
def ptent(x):
    assert 0<=x<=S
    if x==0 or x==S:return Z
    if x==S//2:return LN2
    return neg(add(mul((x,x),logpoint(x)),mul((S-x,S-x),logpoint(S-x))))
def h(a):
    a=clip(a,0,S)
    l,r=ptent(a[0]),ptent(a[1])
    return max(0,min(l[0],r[0])), LN2[1] if a[0]<=S//2<=a[1] else max(l[1],r[1])
def xlog(a):
    if a[0]>0:return mul(a,ln(a))
    assert a[0]==0 and a[1]<S//4,a
    return (0,0) if a[1]==0 else (mul((a[1],a[1]),logpoint(a[1]))[0],0)
q=cn(23423,100000)
qL=mul(q,LN2)
m=cn(123423,200000)
tau=cn(198629907,400000000)
assert 0<tau[0]<=tau[1]<S
def diag(x):return mul(sq(x),add(I,mul(tau,sq(sub(I,x)))))
def diagD(x):return mul(sub(I,x),add(xlog(add(I,x)),xlog(sub(I,x))))
def val(t):return F(int(t[0]),S),F(int(t[1]),S)
def data():
    b=(Path(__file__).parent/"peng-inputs.json").read_bytes()
    assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()=="cbddc8f73873b5a75328ccb58c7a0b98aae11aed"
    inp=json.loads(b)
    A=[(j,cn(j,200),cn(f,OUT),cn(k,OUT)) for j,f,k in inp['anchors']]
    T=[(j,cn(j,200),cn(t,OUT)) for j,_,t in inp['response']]
    assert len(A)==39 and len(T)==59
    return A,T
A,T=data()
HINGES=[cn(v,100) for v in (10,20,30,40,50,55,60,65,70,75,80,90)]
NAMES=['one','x','h','phi','d','early','late','T','B','x(1-x)','k_arc']+['hinge_'+str(t) for t in (10,20,30,40,50,55,60,65,70,75,80,90)]+['log2-h','x^2']
def features(j,lo,hi):
    x=(lo[0],hi[1]); y=clip(sub(I,x),0,S); h0=h(x)
    u=clip((diag(lo)[0],diag(hi)[1]),0,S) # u increasing: u'=2x[1+τ(1-x)(1-2x)]≥0
    P=clip(sqrt(div(h(u),LN2)),0,S)
    # Direct and mean-value W=Q h(u)-Dx; d*phi=W exactly, W≥0, d≤qL*phi from Peng Prop 5.2.
    DX=clip(diagD(x))
    W=sub(mul(q,h(u)),DX)
    mid=(x[0]+x[1])//2; mx=(mid,mid)
    if x[0]>0 and x[1]<S and u[0]>0 and u[1]<S:
        dD=sub(mul(y,ln(div(add(I,x),y))),add(xlog(add(I,x)),xlog(y)))
        du=times(mul(x,add(I,mul(tau,mul(y,sub(I,times(x,2)))))),2)
        der=sub(mul(q,mul(ln(div(sub(I,u),u)),du)),dD)
        Wm=sub(mul(q,h(diag(mx))),diagD(mx))
        W=meet(W,add(Wm,mul(sub(x,mx),der)))
    W=meet(W,(0,mul(qL,sq(P))[1]))
    D=(0,mul(qL,P)[1]) if P[0]==0 else meet(div(W,P),(0,mul(qL,P)[1]))
    jA=bisect_right([p[0] for p in A],j)-1;jT=bisect_right([p[0] for p in T],j)-1
    _,X0,F0,K0=A[jA]; _,X1,F1,K1=A[jA+1]
    span=sub(X1,X0); v=div(sub(x,X0),span)
    E=add(add(F0,mul(v,sub(F1,F0))),mul(mul(v,sub(I,v)),mul(span,sub(K0,K1))))
    V=[sub(sub(mul(sub(z,m),h0),f),mul(k,sub(x,z))) for _,z,f,k in A]
    late=(min(v[0] for v in V),min(v[1] for v in V))
    _,t0,v0=T[jT];_,t1,v1=T[jT+1]
    Tval=clip(add(v0,mul(div(sub(x,t0),sub(t1,t0)),sub(v1,v0))),0,S)
    # j=138 ends at .695: include arc there via this closed cell; j=139 also
    # evaluates its right-hand limiting branch. Thus no actual point is omitted.
    if 114<=j<139:
        B=sqrt(clip(sub(qL,DX)))
    else:
        if 80<=j<100: opt=clip(sqrt(div(h(times(sq(x),2)),LN2)),0,S)
        elif 100<=j<134:opt=I
        else:opt=P
        bump=Z if not 80<=j<134 else clip(mul(cn(58,100),sub(opt,P)))
        B=sqrt(clip(add(W,times(mul(qL,mul(P,bump)),2))))
    xy=mul(x,y)
    if 80<=j<100:k=mul(x,sub(I,times(x,2)))
    elif 100<=j<139:k=sub(x,HALF)
    else:k=mul(xy,sub(I,mul(tau,xy)))
    items=[I,x,h0,P,D,E,late,Tval,B,xy,clip(k)]+[clip(sub(x,a)) for a in HINGES]+[clip(sub(LN2,h0)),sq(x)]
    assert len(items)==25
    return [v[0]*OUT//S for v in items],[ceildiv(v[1]*OUT,S) for v in items]
def boundary(j,i,N):
    n=j*N**3+i*i*(3*N-2*i);return cn(n,200*N**3)
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--sub',type=int,default=192);ap.add_argument('--out',type=Path,default=Path('features-385.npz'));args=ap.parse_args();N=args.sub; assert N>0
    all_lo=[];all_hi=[]
    for j in range(200):
        for i in range(N):
            a,b=features(j,boundary(j,i,N),boundary(j,i+1,N));all_lo.append(a);all_hi.append(b)
        if j%20==19:print('span', j+1,flush=True)
    l=np.array(all_lo,dtype=np.int64);r=np.array(all_hi,dtype=np.int64);assert np.all(l<=r)
    np.savez_compressed(args.out,lo=l,hi=r,sc=np.array(OUT,dtype=np.int64),names=np.array(NAMES))
    print('directed boxes PASS',l.shape,hashlib.sha256(args.out.read_bytes()).hexdigest(),flush=True)
if __name__=='__main__':main()

