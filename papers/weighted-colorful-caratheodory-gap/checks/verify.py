"""Standard-library-only exact diagnostics; analytic proof covers all dimensions."""
from itertools import product,combinations
from math import factorial
from fractions import Fraction
from random import Random

def det(M):
    A=[list(row) for row in M]; n=len(A); s=1;p=1
    for i in range(n-1):
        a=next((j for j in range(i,n) if A[j][i]),None)
        if a is None:return 0
        if a!=i:A[a],A[i]=A[i],A[a];s=-s
        q=A[i][i]
        for j in range(i+1,n):
            for k in range(i+1,n):
                num=A[j][k]*q-A[j][i]*A[i][k]
                assert num%p==0
                A[j][k]=num//p
            A[j][i]=0
        p=q
    return s*A[-1][-1]

def colsdet(P):return det(list(zip(*P)))

def cross(a,b):return a[0]*b[1]-a[1]*b[0]
def contains3(T):
    a,b,c=T
    signs=(cross(a,b),cross(b,c),cross(c,a))
    return min(signs)>0 or max(signs)<0

def planar(C,W,K):
    assert all(contains3(V) for V in C) and [sum(w) for w in W]==[K]*3
    for i,j in combinations(range(3),2):
        for a,b in product(C[i],C[j]):
            assert not cross(a,b)==0 # no rainbow segment through origin
    assert all(p!=(0,0) for V in C for p in V)
    good=[]
    for h in product(range(3),repeat=3):
        if contains3([C[i][h[i]] for i in range(3)]):
            good.append((h,sum(W[i][h[i]] for i in range(3))))
    assert good and min(w for _,w in good)>K
    return good

initial=[[(20,-12),(-11,-8),(14,20)],[(6,-9),(-6,-14),(-4,11)],[(3,-16),(-8,17),(10,-7)]]
W0=[[2,8,2],[1,7,4],[7,4,1]]
assert planar(initial,W0,12)==[((0,1,1),13),((0,2,0),13),((1,0,1),13),((1,2,2),13),((2,1,1),13),((2,2,0),13)]
print('initial exact plane candidate 27 triples; feasible weight13 vs budget12')
C=[[(1,0),(0,1),(-1,-1)],[(4,1),(3,1),(-7,-2)],[(5,1),(5,2),(-10,-3)]]
W=[[2,2,2],[1,1,4],[1,1,4]]
print('simplified plane feasible',planar(C,W,6))

def color_construction(d):
    M=d**(d-1)+1; L=2*d*factorial(d)*M**(d-1)
    Q=[]
    for i in range(d+1):
        u=tuple(L*i**j for j in range(d))
        cheap=[tuple(v+(j==h) for j,v in enumerate(u)) for h in range(1,d)]
        cheap+=[tuple(v-(j!=0) for j,v in enumerate(u))]
        assert all(sum(a[j] for a in cheap)==d*u[j] for j in range(d))
        # Objective labels index 0..d-1 free, d costly; unsigned columns Q.
        Q.append(cheap+[u])
        # Exact affine independence for each signed simplex.
        pts=cheap+[tuple(-v for v in u)]
        A=[tuple(a[j]-pts[-1][j] for j in range(d)) for a in pts[:-1]]
        assert colsdet(A)!=0
    return Q

def validate_choices(d,Q,choices):
    cnt=0
    for idx,opts in choices:
        assert colsdet([Q[i][c] for i,c in zip(idx,opts)])>0
        cnt+=1
    return cnt

rng=Random(1707)
cnt=0
for d in range(3,6):
    Q=color_construction(d)
    m=validate_choices(d,Q,((idx,opts) for idx in combinations(range(d+1),d) for opts in product(range(d+1),repeat=d)))
    assert m==(d+1)**(d+1)
    # Full tuple, exact sign test via cofactors equivalent to convex hull since all d-column minors positive.
    hist={}
    for h in product(range(d+1),repeat=d+1):
        s=[(-1 if j==d else 1)*(-1)**i for i,j in enumerate(h)]
        if min(s)==max(s):
            count=h.count(d);hist[count]=hist.get(count,0)+1
    r=(d+1)//2;R=d+1-r
    expect={r:d**R} if r!=R else {r:2*d**r}
    if r!=R:expect[R]=d**r
    assert hist==expect
    print('d',d,'all unsigned minors',m,'feasible expensive counts',hist)
    cnt+=m
for d in (6,8,12,16):
    Q=color_construction(d)
    m=validate_choices(d,Q,((tuple(sorted(rng.sample(range(d+1),d))),tuple(rng.randrange(d+1) for _ in range(d))) for _ in range(50)))
    print('d',d,'sampled exact unsigned minors',m)
    cnt+=m
print('TOTAL exact unsigned determinant checks',cnt)
