#!/usr/bin/env python3
"""Finite witnesses for CountableProducts-v2; NOT a proof of the theorem.
Execute with ordinary Python 3 (no -O, no dependencies), from the paper folder.
The likelihood, fixed-label, and equal-count controls reuse our earlier private
review controls. The other tests are specific to this proof."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import product, permutations, combinations
from math import fsum, log2, sqrt, cos, sin, hypot
from pathlib import Path
from random import Random

if not __debug__: raise RuntimeError("Run without -O")
STEM = "CountableProducts-v2"
PINS = {
 'tex':'371f6a2d8d982b7fcecf943103c0bc50b2ef5b8781f95b66e4f1297d7f9f9844',
 'pdf':'ceddd48f76139e8500007118c9afe5fea463251eccaaaca5be4683dedc422e1d'
}

def check_pins():
    import base64
    for ext, digest in PINS.items():
        p = Path(STEM+'.'+ext)
        if p.is_file():
            buf = p.read_bytes()
        elif ext == 'tex':
            buf = b''.join(Path('source-'+letter+'.tex').read_bytes() for letter in 'ab')
        else:
            buf = base64.b64decode(b''.join(Path('pdf/%02d.b64'%i).read_bytes().strip()
                                            for i in range(14)), validate=True)
        assert sha256(buf).hexdigest() == digest
        print('PIN', ext, len(buf), digest)
        if ext == 'tex':
            for s in (r'Jaime Nistal',r'AI disclosure',r'\label{likelihood}',r'\label{eq:angularenergy}',
                      r'\label{lem:compare}',r'\label{eq:min}',r'\label{clip-upper}',r'\label{budget}',
                      r'\label{lem:frac}',r'\cite{axsim,axfin}',r'\cite{axaff}',
                      r'\cite[Section~11]{axreal}', r'\le D_m(\mu)+1',
                      r'\MI(F;Y_{s_j\Id}\mid Y_T)'):
                assert s.encode() in buf
            assert b'\\label{eq:allbases}' not in buf
        assert sha256(buf[:200]+b'x'+buf[201:]).hexdigest()!=digest

def kl(P,Q):
    return fsum(x*log2(x/y) for x,y in zip(P,Q) if x)

def mix(P,Q,p):
    return [(1-p)*x+p*y for x,y in zip(P,Q)]

def tv(P,Q):
    return fsum(abs(x-y) for x,y in zip(P,Q))/2

def likelihood():
    rng = Random(2601216)
    def pmf(m):
        a = [rng.randrange(1,1000)**4 for _ in range(m)]
        s = sum(a)
        return [v/s for v in a]
    min_margin = float('inf')
    active = checked = 0
    for k in (2,4,8,16,32):
        for rep in range(240):
            p = 2.0**(-rng.randrange(3,29))
            dim = rng.randrange(3,26)
            P = pmf(dim)
            Qis = [pmf(dim) for i in range(k)]
            Pis = [mix(P, Q, 2.0**(-rng.randrange(1,22))) for Q in Qis]
            delta = max(tv(Pi,P) for Pi in Pis)
            Ms = [mix(Pi,Qi,p) for Pi,Qi in zip(Pis,Qis)]
            M = [fsum(xs)/k for xs in zip(*Qis)]
            infoJ = fsum((1-p)*kl(Pi,W)+p*kl(Qi,W) for Pi,Qi,W in zip(Pis,Qis,Ms))/k
            infoI = fsum(kl(Q,M) for Q in Qis)/k
            # The paper uses the slightly weaker loss log2(1+k*(delta+p)).
            normalized = infoI - log2((1-p)*(1+k*delta)+p*k)
            assert infoJ + 5e-14 >= p*normalized
            min_margin = min(min_margin, infoJ/p-normalized)
            active += normalized > 0
            checked += 1
    assert active > 0
    # Without the contamination penalty, the conclusion is false:
    # P = delta_0, P_i = (1-delta)delta_0 + delta delta_i, Q_i = delta_i.
    k, delta, p = 256, 1/8, 2.0**-24
    Pi, Qi = [1-delta,delta], [0,1]
    W = mix(Pi,Qi,p)
    j_per_p = ((1-p)*kl(Pi,W)+p*kl(Qi,W))/p
    i_rare = log2(k)
    assert j_per_p < i_rare-log2(1+k*p)-4
    assert j_per_p >= i_rare-log2((1-p)*(1+k*delta)+k*p)
    print(f'LIKELIHOOD {checked} finite channels, {active} positive lower bounds; min normalized slack {min_margin:.6f}')
    print(f'CONTAMINATION naive fails: rare-index={i_rare:.6f} vs branch/p={j_per_p:.6f}')

def fixed_cost():
    # Test the event behind fixed-label decoding given the sum.
    # Means at zero; a cut crossing costs at least b in one coordinate.
    q, b = 4, 33
    options = (-64,-33,-32,-3,-2,-1,0,1,2,3,32,33,64)
    events = hidden = 0
    for vals in product(options,repeat=q):
        E = sum(abs(v)*4*q >= b for v in vals) >= 2
        F = 2*abs(sum(vals)) >= b
        changed = max(map(abs,vals)) >= b
        assert not changed or E or F
        hidden += bool(changed and not F)
        events += 1
    assert hidden > 0
    print(f'FIXED-COST {events} vectors; {hidden} cancellations require the second-exception guard')

def suffixes():
    # R,S are exact rational SO(3) rotations scaled by 5. Their axes differ.
    R=((5,0,0),(0,3,-4),(0,4,3))
    S=((3,0,4),(0,5,0),(-4,0,3))
    slots = sorted(set(permutations((0,0,1,1))))
    def step(v,L):
        A=(R,S)[L]
        return tuple(sum(x*y for x,y in zip(v,col)) for col in zip(*A))
    def dot(v,w):
        return sum(x*y for x,y in zip(v,w))
    u=(1,2,4)
    for count in (1,2,3,4):
        out=[]
        for seq in product(slots,repeat=count):
            v=u
            for w in seq:
                for L in w:
                    v=step(v,L)
            out.append(v)
        denom=5**(4*count)
        assert all(dot(v,v) == dot(u,u)*denom**2 for v in out)
        # Each sequence has equal letter counts, hence scalar 2^(2c)/8^(2c)
        # when r_R=2 and r_S=1/8. All projected directions are exact.
        assert len(set(out))>1
        cap = sum(10000*sum((x-denom*y)**2 for x,y in zip(v,u))
                  <= dot(u,u)*denom**2 for v in out)
        print(f'SUFFIX {count} slots: {len(set(out))}/{len(out)} distinct directions; cap .01 at u: {cap}')

def example():
    # Quaternion multiplications on the left by 2+i or 2+j.
    def prefix(q,a):
        w,x,y,z=q
        if a==0: return (2*w-x,w+2*x,2*y-z,2*z+y)
        return (2*w-y,2*x+z,w+2*y,2*z-x)
    def mat(q):
        w,x,y,z=q
        return ((w+2*x)%5,(y+2*z)%5,(-y+2*z)%5,(w-2*x)%5)
    def line(q):
        a,b,c,d=mat(q)
        assert (a*d-b*c)%5==0
        assert a or b or c or d
        u,v=(a,c) if a or c else (b,d)
        if not u:return 5
        return (v*pow(u,-1,5))%5
    elt=(1,0,0,0)
    lines=[line(prefix(elt,a)) for a in range(2)]
    assert lines[0]!=lines[1]
    total=0
    for n in range(1,13):
        seen=set()
        probs=F(0)
        for word in product(range(2),repeat=n):
            q=elt
            for a in word[::-1]: q=prefix(q,a)
            assert sum(x*x for x in q)==5**n
            assert line(q)==lines[word[0]]
            key=min(q,tuple(-x for x in q))
            assert key not in seen
            seen.add(key)
            same=sum(i==j for i,j in zip(word,word[1:]))
            probs+=F(3**same,2*4**(n-1))
            total+=1
        assert len(seen)==2**n and probs==1
    # Positive entropy: each fixed-length rotation product still codes a.
    # Collision on two 1-axis symbols with different scalar exponents.
    # All combined words have mass ratio 1/2 or 3/2 at each join.
    for a,b in product(range(2),repeat=2):
        onecut=F(3 if a==b else 1,4)/F(1,2)
        assert F(1,2)<=onecut<=2
    # On a=(1,1) and t=1,2, no translation. Condition on t in {1,2}:
    # relative weights 8:1; exact map entropy drop 16/81 bits on this pair.
    def entropy(masses):
        tot=sum(masses)
        return fsum((x/tot)*log2(tot/x) for x in masses if x)
    mw=Counter()
    ww=Counter()
    for ts in product((1,2),repeat=2):
        wt=8**ts.count(1)
        q=elt
        scale=1
        for t in ts:
            q=prefix(q,0)
            scale*=2**t
        mw[(scale,q,0)]+=wt
        ww[ts]=wt
    assert len(mw)==3 and len(ww)==4
    assert abs(entropy(ww.values())-entropy(mw.values())-16/81)<1e-14
    print('EXAMPLE',total,'exact signed quaternion tests through length 12, image lines',lines,
          'conditional pair loss 16/81 bits')

def angular():
    # Noncommuting permutations on a three-point probability space. Alphabet
    # 0 & 1 have the same tag. The future contains a_0, a_1; past uses a_-n...a_-1.
    # Test the entropy-drop step for the adjacent cut: after conditioning,
    # F_{n+1}(theta,x) must average F_n(omega,D_{a0}x), not its inverse.
    D=((1,2,0),(0,2,1),(2,0,1))
    T=((6,3,1),(1,6,3),(3,1,6))
    inv=tuple(tuple(s.index(x) for x in range(3)) for s in D)
    star=lambda a:int(a==2)
    bump=(1,3,10) # Any positive mass vector suffices.
    defects=0
    total=0
    biggest=0.
    for n in range(1,7):
        den=3*10**(n+1)
        prob=Counter()
        old=defaultdict(Counter)
        right=defaultdict(Counter)
        rprob=Counter()
        for w in product(range(3),repeat=n+2):
            wt=1
            for a,b in zip(w,w[1:]): wt*=T[a][b]
            tags=tuple(map(star,w))
            A=(tags,w[-2],w[-1])
            B=(tags,w[-1])
            prob[A]+=wt
            rprob[B]+=wt
            for x in range(3):
                y=x
                z=D[w[-2]][x]
                for a in w[:-2][::-1]:
                    y=D[a][y]
                    z=D[a][z]
                old[A][x]+=bump[y]*wt
                right[B][x]+=bump[z]*wt
        assert sum(prob.values())==sum(rprob.values())==den
        J=defaultdict(Counter)
        bad=defaultdict(Counter)
        h_old=h_new=d=h=0.
        for A,wt in prob.items():
            tags,a,b=A
            B=(tags,b)
            V=[old[A][D[a][x]]/(wt*sum(bump)) for x in range(3)]
            W=[right[B][x]/(rprob[B]*sum(bump)) for x in range(3)]
            ref=(1/3,)*3
            h_old+=wt/den*kl(V,ref)
            h_new+=wt/den*kl(W,ref)
            d+=wt/den*kl(V,W)
            h+=wt/den*sum((sqrt(x)-sqrt(y))**2 for x,y in zip(V,W))
            for x in range(3):
                J[B][x]+=old[A][D[a][x]]
                bad[B][x]+=old[A][inv[a][x]]
        assert J==right
        wrong=sum(bad[B]!=right[B] for B in right)
        assert wrong>0
        defects+=wrong
        total+=len(right)
        assert abs(h_old-h_new-d)<2e-13 and d+1e-14>=h and h>0
        biggest=max(biggest,abs(h_old-h_new-d))
    print('ANGULAR',total,'exact tag groups; wrong-inverse control fails on',defects,
          'groups; KL identity and Hellinger bound within 2e-13')

def fractional():
    # Bilateral shift U on l^2(Z), P keeps nonnegative indices. Finite support
    # triangular tent. The derivative ratio diverges, unlike the dyadic energy
    # with s=1/2. For k beyond the support diameter use the exact geometric tail.
    def grad2(f,k):
        return sum((f.get(a,0)-f.get(a+k,0))**2 for a in set(f)|{b-k for b in f})
    def dyadic(f,m):
        r=2**(-.5)
        return sum(r**j*grad2(f,2**j) for j in range(m+1))+2*sum(v*v for v in f.values())*r**(m+1)/(1-r)
    tests=0
    for m in range(3,14):
        n=2**m
        t={i:n-abs(i) for i in range(1-n,n)}
        p={i:v for i,v in t.items() if i>=0}
        ratio=grad2(p,1)/grad2(t,1)
        assert 2*ratio==n+1
        r=dyadic(p,m)/dyadic(t,m)
        assert 0<r<2
        for j in range(0,m+2):
            k=2**j
            assert grad2(p,k)**2<=4*sum(v*v for v in t.values())*grad2(t,k)
            tests+=1
    print('FRACTIONAL',tests,'dyadic projection controls; squared first-difference ratio',ratio,
          'vs fractional %.6f'%r)

def transfer():
    rng=Random(127)
    # Rare event decoupling with bounded density; deliberately tiny p.
    unweighted=0
    tests=0
    for n in range(4,45):
        p=2**-n
        for _ in range(30):
            # Two conditional laws with a rare-event-specific component.
            a=1/2+rng.random()/3
            q0=[p*p,1-p*p]
            q1=[a,1-a]
            base=[(1-p)*x for x in q0]+[p*x for x in q1]
            changed=[x*(.96+.08*rng.random()) for x in base]
            changed=[x/fsum(changed) for x in changed]
            c=min(min(x/y,y/x) for x,y in zip(base,changed))
            def MI(P):
                r=fsum(P[2:])
                A=[x/(1-r) for x in P[:2]]
                B=[x/r for x in P[2:]]
                M=[x+y for x,y in zip(P[:2],P[2:])]
                return (1-r)*kl(A,M)+r*kl(B,M)
            # Directly derived constant from the KL mixture proof.
            lower=c**3*MI(base)-p*((1+c*c*log2(1/c))/c+c**3*log2(2.718281828459046))
            assert MI(changed)>=lower-2e-15
            tests+=1
            unweighted+=lower>0
    assert unweighted>500
    print('TRANSFER',tests,'bounded-density rare channels;',unweighted,'strictly positive lower bounds')

def radial():
    # Adversarial tail amplitudes over 200 orders of magnitude.
    def clip(x,y,r):
        z=max(1.,hypot(x,y)/r)
        return (x/z,y/z)
    trials=0
    for r in (.01,1.,1e4):
        for theta in (1e-8,.0001,.04,.5,2.4):
            for phi in (0.,.95,2.56):
                for amp in (1.e-100,.75,1,1e2,1e12,1.e100):
                    x,y=amp*r*cos(phi),amp*r*sin(phi)
                    c,s=cos(theta),sin(theta)
                    tx,ty=r*1e-5,r*1e-6
                    u,v=clip(c*x-s*y+tx,s*x+c*y+ty,r)
                    a,b=clip(x,y,r)
                    assert hypot(u-a,v-b)<=hypot(tx,ty)+r*(2*abs(sin(theta/2))+1e-12)
                    trials+=1
    print('RADIAL',trials,'isometry controls over 200 orders of magnitude')

def flag_deficit():
    # Analytic negative control for dropping the binary flag from the deficit.
    # X~mu=N(0,100^2), dnu=(1+sin(x)/2)dmu.  S=1, T=2.  For independent
    # noises Z~N(0,1), Zp~N(0,3), the deficit equals I(Zp;X+Z+Zp).
    # E_nu exp(iX)=exp(-5000)+(i/4)(1-exp(-20000)). Using e^(-iZp) and
    # e^(i(X+Z+Zp)) gives a covariance witness, hence TV >= covariance/2.
    from math import exp, log
    dmu = .5*log2(10004/10001)
    cov = (1-exp(-3))*exp(-.5)*(1-exp(-20000))/4
    low = cov*cov/(2*log(2))
    assert dmu < 0.00022 and cov > .14 and low > .014 > 2*dmu
    assert 2*(dmu+1) >= 1 # ceiling in this example
    print(f'FLAG Gaussian control: mu deficit={dmu:.7f}, nu lower witness={low:.7f}; dropping flag fails')

    # Exact finite mixtures with hidden flags; MI(F;Y_S | Y_T) is the
    # correction, not an unrestricted nonnegative term that can be dropped.
    rng = Random(260121602)
    def pmf(m):
        a = [rng.randrange(1,100) for _ in range(m)]
        return [F(v,sum(a)) for v in a]
    def H(rows,indices):
        d = Counter()
        for row,v in rows:
            d[tuple(row[j] for j in indices)] += v
        assert sum(d.values())==1
        return -fsum(float(x)*log2(float(x)) for x in d.values())
    def I(rows,a,b,c):
        return H(rows,a+c)+H(rows,b+c)-H(rows,c)-H(rows,a+b+c)
    count=0
    for _ in range(120):
        # Flag f -> X=x -> fine observation y -> degraded observation z.
        p=pmf(2); px=[pmf(4) for _ in range(2)]
        py=[pmf(3) for _ in range(4)]; pz=[pmf(2) for _ in range(3)]
        rows=[((f,x,y,z),p[f]*px[f][x]*py[x][y]*pz[y][z])
              for f,x,y,z in product(range(2),range(4),range(3),range(2))]
        a=I(rows,(1,),(2,),(3,))
        b=I(rows,(1,),(2,),(0,3))
        flag=I(rows,(0,),(2,),(3,))
        assert abs(a-b-flag)<2e-14 and -2e-14<=flag<=1+2e-14
        assert flag>0
        count+=1
    print('FLAG', count, 'exact probability tables; identity within 2e-14')

if __name__=='__main__':
    check_pins()
    flag_deficit()
    example()
    angular()
    fractional()
    transfer()
    radial()
    likelihood()
    fixed_cost()
    suffixes()
    print('PASS: finite control witnesses only; not a formal proof.')
