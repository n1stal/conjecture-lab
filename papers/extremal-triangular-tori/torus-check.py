"""Independent exact finite audit. Python >=3.9, standard library only."""
import math
from fractions import Fraction as F
from functools import lru_cache
from collections import defaultdict, Counter

def atan(d):
    u=sum(F((-1)**k,(2*k+1)*d**(2*k+1)) for k in range(16))
    return u,u+F(1,33*d**33)
l,h=atan(5);L,H=atan(239)
pi0=F(3141592653589793,10**15); error=F(1,10**14)
assert pi0-error < 16*l-4*H <= 16*h-4*L < pi0+error
D=10**11
assert 2*D*(error+F(2**26,math.factorial(26)))<1
def cos2(n,k):
    k=min(k,n-k); neg=4*k>n
    t=F(n-2*k, n) if neg else F(2*k,n)
    # x <= pi/2. Error from pi0 bounded by error; Taylor remainder deg 25.
    u=(t*pi0)**2
    z=F(1)
    for j in range(12,0,-1):z=1-u*z/((2*j)*(2*j-1))
    w=(1-2*neg)*2*D*z
    return w.numerator//w.denominator  # error < 2 ticks
S=((1,0),(0,1),(1,-1),(-1,0),(0,-1),(-1,1))
def red(h,x,y):
    a,b,c=h; d,r=divmod(y,c);return ((x-b*d)%a,r)
def cyc(n):
    q=[-1]+[0]*(n-1)+[1]
    for j in range(1,n):
        if n%j==0:
            b=polys[j]; u=[0]*(len(q)-len(b)+1)
            for k in reversed(range(len(u))):
                u[k]=q[k+len(b)-1]
                for i,x in enumerate(b):q[k+i]-=u[k]*x
            assert not any(q);q=u
    return q
polys={}
for n in range(1,201):polys[n]=cyc(n)
def alg(n,i,j):
    q=[0]*n;b=polys[n]
    for v in (i,j,i-j):q[v%n]+=1;q[-v%n]+=1
    for k in range(n-len(b),-1,-1):
        m=q[k+len(b)-1]
        for t,x in enumerate(b):q[k+t]-=m*x
    return tuple(q[:len(b)-1])
def orbit(x,y):
    out=set()
    for _ in range(6):
        out.add((x,y));out.add((y,x));x,y=-y,x+y
    return out
def rot(x,y,k,flip):
    if flip:x,y=y,x
    for _ in range(k):x,y=-y,x+y
    return x,y
def equiv(h,t):
    # Check index-equal inclusions under a tiling symmetry.
    a,b,c=h
    return any(red(t,*rot(a,0,k,f))==(0,0) and red(t,*rot(b,c,k,f))==(0,0)
               for k in range(6) for f in (0,1))
def walks(h,m):
    st={(0,0):1}
    for _ in range(m):
        nex=defaultdict(int)
        for (x,y),z in st.items():
            for i,j in S:nex[red(h,x+i,y+j)]+=z
        st=nex
    return st[0,0]
def equals(cands,n):
    # Intervals whose score can equal the winner must all represent
    # precisely the same algebraic integer; there are no unresolved comparisons.
    v=max(z[0] for z in cands)
    w=[z for z in cands if z[0]>=v-12]
    assert len({alg(n,*ij) for _,_,_,pairs in w for ij in pairs})==1
    reps=[]
    for z in w:
        if not any(equiv(z[1],t[1]) for t in reps):reps.append(z)
    assert len({tuple(walks(z[1],k) for k in (3,4)) for z in reps})==len(reps)
    return reps
expected={13:[(13,3,1)],16:[(4,0,4)],19:[(19,7,1)],20:[(4,1,5)],
    24:[(4,3,6)],31:[(31,5,1)],15:[None,(5,1,3)],18:[None,(6,1,3)],
    25:[None,(5,0,5),(25,3,1)],28:[None,(14,4,2)]}
min12=(10*D,None);min23=(10*D,None);tot=0;rec52=None
for n in range(7,201):
    cos=[cos2(n,k) for k in range(n)]
    # Characters enumerated as an annihilator directly on the full n*n root grid.
    cands=[]
    for a in range(1,n+1):
        if n%a:continue
        c=n//a
        for b in range(a):
            h=(a,b,c)
            if len({red(h,x,y) for x,y in S}|{(0,0)})!=7:continue
            tot+=1
            types=tuple(any(red(h,x,y)==(0,0) for x,y in orbit(u,1)) for u in (2,3))
            pairs=[(i,j) for i in range(0,n,c) for j in range(n) if (b*i+c*j)%n==0]
            assert len(pairs)==n
            data=[cos[i]+cos[j]+cos[(i-j)%n] for i,j in pairs];v=min(data)
            # Collect every candidate attaining the exact least eigenvalue.
            short=[p for p,t in zip(pairs,data) if t<=v+12]
            cands.append((v,h,types,short))
    if n<=31:
        top=equals(cands,n); want=expected.get(n,[None])
        assert len(want)==len(top)
        for z in top:
            assert any((z[2][0] if t is None else equiv(z[1],t)) for t in want)
    if n>=32:
        cubes=[z for z in cands if z[2][0]];oth=[z for z in cands if not z[2][0]]
        d=min(t[0] for t in cubes)-max(t[0] for t in oth)-12
        assert d>0;min12=min(min12,(d,n))
    if n==52:
        w=equals([z for z in cands if not z[2][0]],n)
        assert len(w)==2
        assert sum(z[2][1] for z in w)==1
        assert any(equiv(z[1],(26,6,2)) for z in w if not z[2][1])
        rec52=[(z[1],walks(z[1],4)) for z in w]
    if n>=53:
        dset=[z for z in cands if z[2][1]];oth=[z for z in cands if not any(z[2])]
        assert all(not z[2][0] for z in dset)
        d=min(t[0] for t in dset)-max(t[0] for t in oth)-12
        assert d>0; min23=min(min23,(d,n))
print('All n=7..200 passed, simple lattice presentations:',tot)
print('Minimum certified margins (1e-11 units; n)',min12,min23)
print('At 52: nonisomorphic co-runners, HNF and rooted four-walks',rec52)
p=lambda j:16*j**4+8*j**3*10**4-16*j**2*10**8-4*j*10**12+2*10**16
v,j=min((p(j),j) for j in range(-10000,10001))
assert (v,j)==(-27321967171646064,-8681)
assert F(v,10**16)-F(136,20000**2)>F(-11,4)
print('Runner quartic minimum',v,'/10^16 at grid index',j,'with error <=136/20000^2')
