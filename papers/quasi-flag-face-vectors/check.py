
import itertools, math
from collections import Counter

def facevec(F, V):
    q = [0]*(V.bit_count()+1)
    for S in F:
        if S & ~V == 0:
            q[S.bit_count()] += 1
    while len(q)>1 and q[-1]==0:
        q.pop()
    return tuple(q)
def submasks(M):
    s=M
    while True:
        yield s
        if s == 0: break
        s = (s-1)&M
def complexes(n):
    F = {0} | {1<<i for i in range(n)}
    ms = sorted((m for m in range(1<<n) if m.bit_count() >= 2), key=lambda m:(m.bit_count(),m))
    def go(t):
        if t==len(ms):
            yield F
        else:
            m=ms[t]
            yield from go(t+1)
            if all((m^(1<<i)) in F for i in range(n) if m>>i&1):
                F.add(m); yield from go(t+1); F.remove(m)
    yield from go(0)
def flag(F,n):
    V=(1<<n)-1
    bonds={s for s in F if s.bit_count()==2}
    for s in range(1<<n):
        if s not in F and all(q in bonds for q in submasks(s) if q.bit_count()==2):
            return False
    return True
def qflag(F,n,Q):
    if n==0:
        return True
    V=(1<<n)-1
    for i in range(n):
        vi=1<<i
        W=sum(1<<j for j in range(n) if j!=i and ((1<<j)|vi) in F)
        if all((s in F)==((s|vi) in F) for s in submasks(W)):
            if facevec(F,V^vi) in Q[n-1] and facevec(F,W) in Q[W.bit_count()]:
                return True
    return False
def make(n, edges, filled=()):
    return {0} | {1<<v for v in range(n)} | {sum(1<<i for i in e) for e in edges} | {sum(1<<i for i in e) for e in filled}
Q=[]; flag_vectors=[]; counts=[]
for n in range(6):
    V=(1<<n)-1
    A=set();B=set()
    C=Counter()
    for F in complexes(n):
        C['complexes']+=1
        fv=facevec(F,V)
        h=qflag(F,n,Q)
        f=flag(F,n)
        if h:
            A.add(fv); C['quasi']+=1
        if f:
            B.add(fv); C['flag']+=1
        if h and not f: C['quasi_not_flag']+=1
    Q.append(A);flag_vectors.append(B);counts.append((n,dict(C),sorted(A-B)))
assert all(A==B for A,B in zip(Q[:5],flag_vectors[:5]))
w=make(5,itertools.chain(itertools.product([0,4],[1,2,3]),[(1,2)]),[(4,1,2)])
assert qflag(w,5,Q) and facevec(w,31)==(1,5,7,1) and (1,5,7,1) not in flag_vectors[5]
mutation=w|{(1<<0)|(1<<1)|(1<<2)}
assert flag(mutation,5) and facevec(mutation,31)==(1,5,7,2)
print(counts)

def C2(k): return k*(k-1)//2
q=[0]; mu=0
for n in range(1,1001):
    simplified=q[-1]+min(n-1,(1+math.isqrt(1+8*mu))//2)
    q.append(max(a+min(q[-1],C2(n-1)-C2(a)) for a in range(n)))
    assert q[-1]==simplified
    mu=C2(n)-q[-1]
    if n>6: assert q[-1]>n*n//4
assert q[:9]==[0,0,1,2,4,6,9,13,17]
print('Exact small-vertex enumeration, 1,000 recurrence checks and filled-triangle negative control PASS.')

def poly_multiply(a,b):
    answer=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            answer[i+j]+=x*y
    return tuple(answer)
pure=make(6,itertools.chain([(2,3),(3,1),(1,4)],itertools.product([0,5],[1,2,3,4])),
          [(5,2,3),(5,3,1),(5,1,4),(0,2,3),(0,1,4)])
assert facevec(pure,63)==(1,6,11,5)
assert qflag(pure,6,Q)
assert all(any(T & E == E for T in pure if T.bit_count()==3)
           for E in pure if E.bit_count()==2)
assert poly_multiply((1,5,7,1),(1,1))==(1,6,12,8,1)
assert poly_multiply(poly_multiply((1,2),(1,2)),(1,2))==(1,6,12,8)
assert poly_multiply((1,6,11,5),(1,1))==(1,7,17,16,5)
assert poly_multiply((1,3,1),poly_multiply((1,2),(1,2)))==(1,7,17,16,4)
print('Pure balanced base eligibility and both coned face-polynomial checks PASS.')

