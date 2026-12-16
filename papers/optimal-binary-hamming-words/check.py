#!/usr/bin/env python3
"""Construct and verify optimal binary words with distinct pairwise Hamming distances.

Python 3.10+, standard library only. Put beside all.bin.xz.
python3 check.py                     verify all finite budgets and direct witnesses
python3 check.py --literal           also expand the direct terminal certificates
python3 check.py --tail 4226         construct and verify terminal words
python3 check.py --words 326 > out   expand and check all words before output
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import isqrt
from pathlib import Path
import hashlib
import lzma
import sys

def require(c,*args):
    if not c:raise ValueError(*args)

def lower(n):
    return min(max(2*u*(n-u)-1, n*(n-1)-2*u*(n-u))for u in range(n+1))

def count(n):
    k=isqrt(n-1)
    if (k^n)&1:
        k=min([k-1,k+1],key=lambda j:abs(n-1-j*j))
    elif k*k<n-1 and abs(n-1-(k+2)**2)<abs(n-1-k*k):
        k+=2
    a=(n-k*k)//2
    require(n==k*k+2*a and 2-k<=a<=k+1)
    return k,a

# Seed, common marks, own blocks, previous blocks, terminal marks and offsets.
TABLE = [
    ([0,0,0x300,0x80,0x7c,0xc3],
     [0x00b22,0x00c22,0x008f6,0xff03a],
     [0x81e0,0xf1fc,0xc1f0,0xfe00],
     [0x81f3,0xd1f0,0xa1f4,0x3e1a],
     {3:(0x1fc68,0x0ff8,3),2:(0xffb64,0x12fe,2)}),
    ([0,0,0x3c0,0x200,0x13c,0x03],
     [0x204bb,0x205fc,0x206c3,0x3fa30],
     [0x1c0f8,0x180c0,0x180e0,0x1ff00],
     [0x181f2,0x180e7,0x180db,0x13e14],
     {3:(0x27aff,0x0fd7,1),2:(0x3f9d7,0x00efe,2)})]

def masks(delta):
    seed, base, own, prev, end = TABLE[delta]
    S, J = 20-2*delta, 16+delta
    require(all(x < 1 << S for x in seed+base+[y[0] for y in end.values()]))
    require(all(x < 1 << J for x in own+prev+[y[1] for y in end.values()]))
    types = [0,2,0,1,1,2]
    seedlanes = [[] for _ in range(4)]
    for i,j in combinations(range(6),2):
        seedlanes[types[i]^types[j]].append((seed[i]^seed[j]).bit_count())
    require(list(map(sorted,seedlanes)) == [[2,4,6],[1,3,5,7],[0,2,4,6],[1,3,5,7]])
    lanes = [[] for _ in range(4)]
    diag = []
    for x in range(4):
        require(prev[x].bit_count()==8)
        for a, y in zip(seed,types):
            lanes[x^y].append((base[x]^a).bit_count()+own[x].bit_count())
        diag.append((own[x]^prev[x]).bit_count()+own[x].bit_count()-8)
    require(sorted(diag)==[0,2,4,6])
    for x,y in combinations(range(4),2):
        g=x^y
        lo=8 if g==2 else 9
        hi=lo+14
        base_d=(base[x]^base[y]).bit_count()
        same=base_d+(own[x]^own[y]).bit_count()
        lanes[g].append(same)
        ordered=[base_d+(own[i]^prev[j]).bit_count()+own[j].bit_count()-8
                 for i,j in [(x,y),(y,x)]]
        special=3 in (x,y)
        require(same==(hi if special else lo))
        require(sorted(ordered)==([hi,hi+2] if special else [lo-2,lo]))
        require((prev[x]^prev[y]).bit_count()==(12 if special else 4))
    for g in range(4):
        require(sorted(lanes[g])==list(range(8+g%2,19 if g==0 else 23+g%2,2)))
    h=[2*delta,1,2,1]
    for t,(A,T,c) in end.items():
        for x in range(4):
            require((T&prev[x]).bit_count()==5)
            f=sorted(c-s.bit_count()+2*(A&s).bit_count()
                     for s,y in zip(seed,types) if y==x)
            require(f==([] if x==3 else [h[t^x],h[t^x]+2]))
            w=c-base[x].bit_count()-own[x].bit_count()
            w+=2*((base[x]&A).bit_count()+(own[x]&T).bit_count())
            require(w==4+h[t^x])

def targets(k,mu):
    n=k*k+2*mu
    N=n*(n-1)//2
    delta=int(mu>=1)
    gap=max(-mu,mu-1)
    Q=N+gap
    require(2-k<=mu<=k+1 and Q==lower(n))
    b,e=divmod((n-k)//2,2)
    R=b-2
    p=2*b*(b-1)
    q=k+2+2*e
    F=[2*p+2*b*i for i in range(1,q+1)]
    require(Q==2*F[-1]+(2*k+2)*e-delta+2*gap*(1-delta))
    t=[3]*(q-e)+[2]*e
    h=[2*delta,1,2,1]
    d={}
    for i in range(2,q):
        d[0,i]=F[i]-h[3^t[i]]
        d[1,i]=d[0,i]-2
    holes=[F[i]-h[0]-j for i in (0,1) for j in (0,2)]
    if not e:
        d[0,1]=holes.pop()
    else:
        d[0,1]=F[-1]-h[0]+2
        for i in range(k):
            d[i+2,q-2]=F[-1]-h[0]+4+2*i
            d[i+2,q-1]=F[-1]+1+2*i
        d[q-2,q-1]=F[-1]+2*k+1
    gaplist=list(range(2*p-4*b+8,2*p-h[0]+1,2))
    if delta:
        require(len(gaplist)>=gap)
        gaplist=gaplist[gap:]
    else:
        for i in range(gap):
            d[2+i,3+i]=F[-1]+(2*k+2)*e+2*(i+1)
    gaplist+=holes
    other=[ij for ij in combinations(range(2,k+2),2)if ij not in d]
    require(len(gaplist)==len(other))
    d.update(zip(other,gaplist))
    require(len(d)==q*(q-1)//2 and all(0<=i<j<q for i,j in d))
    # The regular/core prefixes are full up to lo. Check only terminal
    # positions outside the q long arithmetic blocks for ranks r>=0.
    dsmall=[[],[],[],[]]
    for i in range(q):
        for x in range(3):
            g=t[i]^x
            dsmall[g].extend((F[i]-h[g],F[i]-h[g]-2))
    for (i,j),v in d.items():
        dsmall[t[i]^t[j]].append(v)
    for g in range(4):
        low=list(range(2*p-4*b+8+2*delta*gap,2*p-h[0]+1,2))if g==0 else []
        holes=[f-h[g]-x for f in F for x in (0,2)]
        count=((k+1)*e+(1-delta)*gap if g==0 else (k+1)*e if g==1 else 0)
        hi=[F[-1]-h[g]+2*(x+1)for x in range(count)]
        require(sorted(dsmall[g])==low+sorted(holes)+hi,"lane",k,mu,g)
    hi=[Q-F[-1]-delta,Q-F[-1]+delta-1-2*gap*(1-delta),F[-1]-2,F[-1]-1]
    require(hi[0]+2==Q-hi[2+delta] and
            hi[1]+2+2*gap*(1-delta)==Q-hi[3-delta])
    # Non-main blocks. Only one terminal type may differ from 3.
    A=TABLE[delta][-1]
    M=4*(b-2)**2-4
    nu=12*(R//2)
    ell=(M-nu)//2
    W=Q-(20-2*delta)-(16+delta)*R-2*M
    u=[]
    for i,ti in enumerate(t):
        x,y,c=A[ti]
        u.append(F[i]-c-x.bit_count()-R*y.bit_count()-M)
        require(u[-1]==(2*(i+1)+3-delta)*b-7-(ti==2)*(3-2*delta))
    for (i,j) in d:
        x,y,_=A[t[i]]
        xx,yy,_=A[t[j]]
        d[i,j]-=(x^xx).bit_count()+R*(y^yy).bit_count()
    return q,ell,W,u,d

# Optional independent expansion of all 261 terminal-only certificates.
# No random choices. Walsh rows use binary-reversed indices, so row 2j or
# 2j+1 of a merged block restricts to row j up to sign on each child.
def expand(n, data):
    k, mu = count(n)
    delta = int(mu>=1)
    seed, base, own, prev, end = TABLE[delta]
    S, J = 20-2*delta, 16+delta
    b,e = divmod((n-k)//2,2)
    R = b-2
    q = k+2+2*e
    M = 4*R*R-4
    offset = S+J*R
    one = (1<<lower(n))-1
    out = []
    def add(t,v):
        out.append(v ^ (one if t>=2 else 0))
    for t,x in zip([0,2,0,1,1,2], seed):
        add(t,x)

    # One byte for four consecutive duos.
    def parity(x): return x.bit_count()&1
    codes = [sum(1<<(2*j+parity(t&j)) for j in range(4)) for t in range(4)]
    special = []
    used = []
    width = 0
    previous = [0]*4
    for i in range(R):
        u = i*i+2*i-3*(i%2)
        while width<u:
            L,c = 4,0
            while used and used[-1][0] == L:
                c = 2*max(c, used.pop()[1])
                L *= 2
            used.append([L,c])
            width += 4
        require(width==u)
        row = bytearray()
        for block in used:
            L,c = block
            require(c<L)
            j = int(format(c, "0%db"%(L.bit_length()-1))[::-1],2)
            row.extend(255*parity(j&x) for x in range(L))
            block[1] += 1
        if i%2:
            special.append(u)
        for t in range(4):
            main = int.from_bytes(bytes(z^codes[t] for z in row),"little")
            if i%2:
                slots = [0,1,2+t]+[6+h for h,P in enumerate(combinations(range(4),2)) if t in P]
                main |= sum(3<<(2*j) for j in slots) << (8*u)
            marks = base[t] | previous[t] | (own[t]<<(S+J*i))
            add(t, marks | (main<<offset))
            previous[t] |= prev[t]<<(S+J*i)
    X,Y = data
    # One byte represents four duos, with two free bits in an ordinary
    # byte. A special block overwrites three consecutive bytes.
    def spread(value):
        return (3 if value&1 else 12) | (48 if value&2 else 192)
    lut = [bytes(spread(x>>j) for j in (0,2,4,6)) for x in range(256)]
    size = (M-12*len(special))//4
    for i,(x,y) in enumerate(zip(X,Y)):
        t = 2 if e and i==q-1 else 3
        A,T,_ = end[t]
        marks = A | (sum(T<<(J*j) for j in range(R)) << S)
        free = b''.join(lut[j] for j in x.to_bytes((size+3)//4,'little'))[:size]
        main = bytearray()
        pos = 0
        for u in special:
            reach = u-len(main)
            require(reach>=0)
            main += free[pos:pos+reach]
            pos += reach
            main += bytes([255,15,0])
        main += free[pos:]
        require(len(main)*4==M)
        add(t, marks | (int.from_bytes(main,'little')<<offset) | (y<<(offset+2*M)))
    return out

ARCHIVE = Path(__file__).with_name('all.bin.xz')
DIGEST = '0b73f732f16668a553c2f55d241233413d2750040933f5231cda8b215c4f94eb'


def read_archive():
    packed = ARCHIVE.read_bytes()
    require(hashlib.sha256(packed).hexdigest() == DIGEST, "archive hash")
    raw = lzma.decompress(packed)
    pos = 0

    def integer(size):
        nonlocal pos
        width = (size+7)//8
        end = pos+width
        require(end <= len(raw), "short archive")
        value = int.from_bytes(raw[pos:end], "little")
        require(value.bit_length() <= size, "nonzero padding")
        pos = end
        return value

    def matrix(q, width):
        data = integer(q*width)
        mask = (1 << width)-1
        return [(data >> (width*i)) & mask for i in range(q)]

    for n in range(2, 124):
        Q = lower(n)
        yield n, [integer(Q) for _ in range(n)]
    old = 123
    while pos < len(raw):
        n = integer(16)
        require(old < n <= 534, "archive order", n)
        old = n
        k, mu = count(n)
        q, ell, W, _, _ = targets(k, mu)
        yield n, (matrix(q,ell), matrix(q,W))
    require(pos == len(raw), "archive trailing bytes")


def check_words(n, words):
    Q = lower(n)
    require(len(words) == n and all(0 <= x < 1<<Q for x in words))
    used = bytearray(Q+1)
    for i,j in combinations(range(n),2):
        d = (words[i] ^ words[j]).bit_count()
        require(d and not used[d], "repeated/zero", n,i,j,d)
        used[d] = 1
    require(sum(used) == n*(n-1)//2)


def check_tail(n, data):
    k, mu = count(n)
    q, ell, W, u, d = targets(k, mu)
    X, Y = data
    require(len(X)==len(Y)==q and [y.bit_count() for y in Y]==u, "weight", n)
    require(all(0<=x<1<<ell for x in X) and all(0<=y<1<<W for y in Y))
    for (i,j),y in d.items():
        value = 4*(X[i]^X[j]).bit_count()+(Y[i]^Y[j]).bit_count()
        require(value==y, "metric",n,i,j,value,y)
    return q*(q-1)//2


def cases():
    return dict(read_archive())

def nearest(a,b):
    """Round signed a/b to a nearest integer, ties to even."""
    q,r=divmod(a,b)
    return q+int(2*r>b or (2*r==b and q%2==1))

def plan(R,ell,cost):
    """R[i][j] is the remaining inner product before padding."""
    q=len(R); r=1<<(q-1).bit_length(); m=r//2
    pad=(ell-cost)%r
    fine=(q-1+q%2)*4*m*(m.bit_length()-2)
    deg=[0]*q
    multi={}
    residual={}
    for i,j in combinations(range(q),2):
        x=R[i][j]-pad
        require(x%4==0)
        w=(abs(x)+m-1)//r
        deg[i]+=w;deg[j]+=w
        multi[i,j]=-w if x<0 else w
        residual[i,j]=x-r*multi[i,j]
        require(abs(residual[i,j])<=m)
    Delta=max(deg)
    mu=max(map(abs,multi.values()))
    budget=cost+pad+fine+r*(Delta+mu)
    return budget, pad, fine, Delta, mu, multi, residual


def finite(C,ell):
    q=len(C)
    for kind,denominator in ((0,1),(1,1),(1,2)):
        R=[[x//2 for x in row] for row in C]
        groups=[]
        cost=0
        for step in range(121):
            data=plan(R,ell,cost)
            if data[0]<=ell:
                return data, ('cuts',groups), (kind,denominator,step)
            if cost+data[2]>=ell:break
            if kind==0:
                order=[(step+i)%q for i in range(q)]
            else:
                order=sorted(range(q),key=lambda i:-sum(map(abs,R[i])))
            s=[0]*q
            def product(i):
                return sum(x*y for x,y in zip(R[i],s))
            for i in order:
                s[i]=1 if product(i)>=0 else -1
            for _ in range(5):
                changed=False
                for i in order:
                    if product(i)*s[i]<0:
                        s[i]*=-1
                        changed=True
                if not changed:break
            gain=sum(s[i]*product(i) for i in range(q))
            w=4*max(1,nearest(gain,4*q*(q-1)*denominator))
            groups.append((w,s))
            cost+=w
            for i,j in combinations(range(q),2):
                R[i][j]-=w*s[i]*s[j]
                R[j][i]=R[i][j]
    raise ValueError("no integer budget")


def data(k,a):
    n=k*k+2*a
    q,ell,W,u,d=targets(k,a)
    r=1<<(q-1).bit_length()
    tau=(W-6*q-r)//(r*r)
    require(tau>0)
    V=tau*r*r
    S=[(v-3*(i+1))//r for i,v in enumerate(u)]
    require(all(0<=v<=r*tau for v in S))
    return q,r,ell,W,u,d,tau,S


def overlap(tau,x,y):
    """Sum of t_ih*t_jh over tau blocks, counts rounded up in first blocks."""
    a,u=divmod(x,tau); b,v=divmod(y,tau)
    return a*b*tau+b*u+a*v+min(u,v)


def large(C,k,a):
    q,r,ell,W,u,d,tau,S=data(k,a)
    b=(k*k+2*a-k)//4
    alpha=tau*r*r//2
    cnt=(3*b*k+2*r*r-1)//(2*r*r)
    width=cnt*r*r
    s=[]
    for i in range(q):
        v=alpha-36*b+r*S[i] if 2<=i<k+2 else 0
        require(v>=0)
        h=isqrt(((cnt*r*v)**2)//(6*(alpha-24*b)*width))
        s.append((cnt*r+h+1)//2)
    require(all(0<=v<=r*cnt for v in s))
    R=[[0]*q for _ in range(q)]
    for i,j in combinations(range(q),2):
        inner=width-2*r*(s[i]+s[j])+4*overlap(cnt,s[i],s[j])
        R[i][j]=R[j][i]=C[i][j]//2-inner
    p=plan(R,ell,width)
    require(p[0]<=ell)
    return p,('field',cnt,s),('analytic',)


def verify_budgets(literal=False):
    explicit=cases()
    masks(0)
    masks(1)
    direct = set()
    pairs = tails = 0
    for n,data in explicit.items():
        if n < 124:
            check_words(n,data)
            pairs += n*(n-1)//2
        else:
            tails += check_tail(n,data)
            direct.add(n)
            if literal:
                check_words(n, expand(n,data))
                pairs += n*(n-1)//2
    print("Direct words: verified pairs", pairs, flush=True)
    print("Direct tails: verified cases", len(direct), "terminal pairs", tails, flush=True)
    require(len(direct)==261)
    require(len(explicit)==383 and all(i in explicit for i in range(2,124)))
    require(tails==46633)
    if literal:require(pairs==10377324)
    how=Counter()
    most=0
    tested=0
    for k in range(11,65):
        for a in range(2-k,k+2):
            n=k*k+2*a
            if n<124:continue
            require(count(n)==(k,a))
            if n in explicit:
                direct.remove(n)
                continue
            require(k>=18)
            C,ell,_=auxiliary(k,a)
            p,groups,info=finite(C,ell)
            how[info[:2]]+=1
            most=max(most,info[2])
            if k==64:
                large(C,k,a)
                tested+=1
        if k%8==0:
            print('through',k,'finite certificates',sum(how.values()),flush=True)
    print('finite methods',dict(how),'max steps',most,'analytic overlap',tested)
    require(not direct and how=={(0,1):3775,(1,1):2,(1,2):1} and most==117 and tested==128)
    print("PASS")


def auxiliary(k,a):
    q,r,ell,W,u,d,tau,S=data(k,a)
    C=[[0]*q for _ in range(q)]
    tail=[]
    for i in range(q):
        z=(1<<(u[i]-3*(i+1)-S[i]*r))-1
        for j in range(i):
            dot=overlap(tau,S[i],S[j])+(z&tail[j]).bit_count()
            numerator=u[i]+u[j]-d[j,i]
            require(numerator%2==0)
            w=(numerator//2-dot)%4
            z|=(((1<<w)-1) | (((1<<(3-w))-1)<<3))<<(r+6*j)
            delta=d[j,i]-u[i]-u[j]+2*(dot+w)
            require(delta%8==0)
            C[i][j]=C[j][i]=2*ell-delta
        z|=7<<(r+6*i)
        require(z.bit_count()+S[i]*r==u[i])
        tail.append(z)
    return C,ell,tail


@lru_cache(maxsize=None)
def field_tables(r):
    """Find a primitive binary polynomial of degree log2 r by multiplication by x."""
    for polynomial in range(r+1,2*r,2):
        exp=[]
        log=[-1]*r
        x=1
        while log[x]<0:
            log[x]=len(exp)
            exp.append(x)
            x<<=1
            if x&r:x^=polynomial
        if x==1 and len(exp)==r-1:
            return exp+exp,log
    raise ValueError("no binary field")


def field_words(q,r,cnt,S):
    """One bit at (x,y) precisely if x + i*y belongs to the first t_ih residues."""
    exp,log=field_tables(r)
    out=[]
    for i in range(q):
        u,v=divmod(S[i],cnt)
        def block(t):
            row=bytearray()
            for y in range(r):
                w=exp[log[i]+log[y]] if i and y else 0
                piece=sum(1<<(x^w) for x in range(t))
                row.extend(piece.to_bytes(r//8,'little'))
            return bytes(row)
        segment=(block(u+1)*v if v else b'')+block(u)*(cnt-v)
        out.append(int.from_bytes(segment,'little'))
    return out


def colors(q,edges,Delta,mu):
    """Colour the loopless signed multigraph; signs are used after colouring."""
    cap=Delta+mu
    free=[(1<<cap)-1 for i in range(q)]
    adj=[{} for i in range(q)]

    def first(bits):
        return (bits & -bits).bit_length()-1

    def bind(x,y,c):
        bit=1<<c
        require((free[x]&free[y]&bit)!=0)
        adj[x][c]=y;adj[y][c]=x
        free[x]^=bit;free[y]^=bit

    def cut(x,y,c):
        require(adj[x].pop(c)==y and adj[y].pop(c)==x)
        free[x]|=1<<c;free[y]|=1<<c

    def path(x,c,d):
        p=[]
        while c in adj[x]:
            y=adj[x][c]
            p.append((x,y,c))
            x=y
            c,d=d,c
        return p,x

    def extend(x,y):
        # Fan vertices are in discovery order; predecessor records
        # (earlier fan vertex, color on its child's spoke).
        pred={y:None}
        fan=[y]
        def rotate(z,c):
            while z!=y:
                w,d=pred[z]
                cut(x,z,d)
                bind(x,z,c)
                z,c=w,d
            bind(x,z,c)
        seen={}
        for z in fan:
            both=free[z]&free[x]
            if both:
                rotate(z,first(both))
                return
            avail=free[z]
            while avail:
                b=first(avail)
                avail^=1<<b
                if b in seen:
                    a=first(free[x])
                    w=seen[b]
                    _,dest=path(x,b,a)
                    start=z if dest==w else w
                    chain,end=path(start,a,b)
                    require(end!=x)
                    for step in chain:cut(*step)
                    for i,j,c in chain:bind(i,j,a+b-c)
                    rotate(start,a)
                    return
                seen[b]=z
                v=adj[x][b]
                if v not in pred:
                    pred[v]=(z,b)
                    fan.append(v)
        raise ValueError("fan failure")

    for x,y in sorted(edges,key=lambda ij:-abs(edges[ij])):
        for _ in range(abs(edges[x,y])):
            both=free[x]&free[y]
            if both:
                bind(x,y,first(both))
            else:
                extend(x,y)
    for i,j in combinations(range(q),2):
        require(sum(y==j for y in adj[i].values())==abs(edges[i,j]))
    return adj


@lru_cache(maxsize=None)
def walsh_bits(length):
    # Bit one denotes a negative sign. Row zero is constant +1.
    out=[0]
    h=1
    while h<length:
        out=[x|(x<<h) for x in out]+[x|(((1<<h)-1-x)<<h) for x in out]
        h*=2
    require(h==length)
    return out


@lru_cache(maxsize=None)
def conference(L):
    if L==1:return ((1,),)
    h=L//2
    G=conference(h)
    A=tuple(row+row for row in G)
    B=tuple(tuple(-x for x in row)+row for row in zip(*G))
    return A+B


def factors(q):
    p=q-1+(q%2)
    for i in range(p):
        yield [(i,p)]+[((i-j)%p,(i+j)%p) for j in range(1,(p+1)//2)]


def free_words(k,a,p,groups):
    q,r,ell,W,u,d,tau,S=data(k,a)
    budget,pad,fine,Delta,mu,edges,errors=p
    require(budget<=ell and (ell-budget)%r==0)
    rows=[bytearray() for i in range(q)]
    rbytes=r//8
    mask=(1<<r)-1
    walsh=walsh_bits(r)
    plus=[w.to_bytes(rbytes,'little') for w in walsh]
    minus=[(w^mask).to_bytes(rbytes,'little') for w in walsh]
    adj=colors(q,edges,Delta,mu)
    for c in range(Delta+mu):
        fresh=0
        for i in range(q):
            j=adj[i].get(c)
            if j is not None and j<i:continue
            rows[i].extend(plus[fresh])
            if j is not None:
                rows[j].extend((minus if edges[i,j]<0 else plus)[fresh])
            fresh+=1
    for i in range(q):
        rows[i].extend(plus[i]*((ell-budget)//r))

    # Fine correction: block of 4m bits per scale and matching.
    m=r//2
    E=walsh_bits(4)
    for pairs in factors(q):
        a0=1
        while a0<=m//4:
            L=m//a0
            H=walsh_bits(a0)
            G=conference(L)
            for pos,(i,j) in enumerate(pairs):
                x,y=divmod(pos,a0)
                want=errors[min(i,j),max(i,j)] if j<q and i<q else 0
                lo=hi=0
                for h in range(L):
                    if x!=h:
                        A=E[1];B=E[2]
                        if G[x][h]<0:A^=15;B^=15
                    else:
                        A=E[3]
                        B=(E[3] if want>0 else E[3]^15) if abs(want)&(4*a0) else E[0]
                    for l in range(a0):
                        tw=15*((H[y]>>l)&1)
                        lo|=(A^tw)<<(4*(h*a0+l))
                        hi|=(B^tw)<<(4*(h*a0+l))
                if i<q:rows[i].extend(lo.to_bytes(m//2,'little'))
                if j<q:rows[j].extend(hi.to_bytes(m//2,'little'))
            a0*=2
    offset=len(rows[0])*8
    if groups[0]=='field':
        cnt,s=groups[1:]
        seed=field_words(q,r,cnt,s)
        used=cnt*r*r
    else:
        seed=[0]*q
        used=0
        for w,signs in groups[1]:
            block=((1<<w)-1)<<used
            for i,z in enumerate(signs):
                if z<0:seed[i]|=block
            used+=w
    require(offset+used+pad==ell and all(8*len(x)==offset for x in rows))
    return [int.from_bytes(row,'little')|(seed[i]<<offset) for i,row in enumerate(rows)]


def construct(n, archive=None):
    require(n>=124)
    if archive is None:archive=cases()
    if n in archive:
        check_tail(n,archive[n])
        return archive[n], ('direct',)
    k,a=count(n)
    q,r,ell,W,u,d,tau,S=data(k,a)
    C,ell,tail=auxiliary(k,a)
    p,groups,kind=large(C,k,a) if k>=64 else finite(C,ell)
    X=free_words(k,a,p,groups)
    Y=[x|(z<<(tau*r*r)) for x,z in zip(field_words(q,r,tau,S),tail)]
    check_tail(n,(X,Y))
    return (X,Y),kind+(ell,p[0])


def main():
    if sys.argv[1:] in [[], ['--literal']]:
        verify_budgets(len(sys.argv)==2)
        return
    require(len(sys.argv)==3 and sys.argv[1] in ('--tail','--words'))
    n=int(sys.argv[2])
    require(n>=2)
    if n<124:
        words=cases()[n]
    else:
        pair,info=construct(n)
        if sys.argv[1]=='--tail':
            print(n,info,"all terminal equations verified")
            return
        words=expand(n,pair)
    check_words(n,words)
    if sys.argv[1]=='--words':
        print(n,lower(n))
        for word in words:print(format(word,'x'))
    else:print(n,'direct', 'all distances verified')


if __name__=='__main__':
    main()

