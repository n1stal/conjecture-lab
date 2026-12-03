#!/usr/bin/env python3
"""Exact finite checks for the one-PR construction.

No LP, floating-point optimization, or Lean dependency. The mathematical
all-real theorem is in PROOF.md; this program independently replays the
finite wiring/cycle identities and constructs a rational Schmidt witness.
"""
from fractions import Fraction as F
from itertools import product
from argparse import ArgumentParser


def raw_joint(a, b, s, t):
    f, a0, a1 = a
    g, b0, b1 = b
    return sum((a0, a1)[u] == s and (b0, b1)[u ^ (f & g)] == t for u in (0, 1))


def canon(a):
    f, a0, a1 = a
    if a0 == a1:
        return (0, a0, a1)
    return a


def type_graph():
    raw = list(product((0, 1), repeat=3))
    for a, b, s, t in product(raw, raw, (0, 1), (0, 1)):
        assert raw_joint(a, b, s, t) == raw_joint(canon(a), canon(b), s, t)
    # party=0 Alice, party=1 Bob; sigma=1 means plus on returned bit 0.
    cycle = [(0, 0, 1), (1, 0, 1), (0, 1, 1), (1, 1, 0),
             (0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 1)]
    for i, (pa, f, a) in enumerate(cycle):
        for j, (pb, g, b) in enumerate(cycle):
            adj = pa != pb and (a ^ b ^ (f & g)) == 0
            assert adj == ((j-i) % 8 in (1, 7))
        assert cycle[(i+4) % 8] == (pa, f, 1-a)
    def step(a, b):
        assert (b-a) % 8 in (1, 7)
        return 1 if (b-a) % 8 == 1 else -1
    for a, u, v, b in product(range(8), repeat=4):
        if all((y-x) % 8 in (1,7) for x,y in [(a,u),(u,b),(a,v),(v,b)]):
            assert step(a,u)+step(u,b) == step(a,v)+step(v,b)


def lat(z):
    return (1-z*z)/(1+z*z), 2*z/(1+z*z)


def dot(a, b):
    return a[0]*b[0]+a[1]*b[1]


def azimuth(m):
    first = [lat(F(j,m)) for j in range(m+1)]
    second = [(-y,x) for x,y in first]
    assert first[-1] == second[0]
    w = first + second[1:]
    assert len(w)==2*m+1 and w[-1]==(-w[0][0],-w[0][1])
    assert all(dot(x,x)==1 for x in w)
    return w


def cadd(z,w): return (z[0]+w[0],z[1]+w[1])
def cmul(z,w): return (z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0])
def cconj(z): return (z[0],-z[1])
def csum(xs):
    out=(F(0),F(0))
    for x in xs: out=cadd(out,x)
    return out

def pauli(x,a):
    X,Y,Z=x
    return [[((1+a*Z)/2,F(0)),(a*X/2,-a*Y/2)],
            [(a*X/2,a*Y/2),((1-a*Z)/2,F(0))]]

def physical_check(q,s,t,h,u,w):
    # Independent exact complex 2x2 matrix arithmetic on representative
    # rational Bloch vectors; no trigonometry or floating-point tolerances.
    xs=[(u[i]*w[j][0],u[i]*w[j][1],h[i])
        for i in (0,len(h)//2,len(h)-1)
        for j in (0,len(w)//2)]
    identity=[[(F(1),F(0)),(F(0),F(0))],[(F(0),F(0)),(F(1),F(0))]]
    for x in xs:
        assert sum(v*v for v in x)==1
        P=pauli(x,1); M=pauli(x,-1)
        for A in (P,M):
            for i,j in product(range(2),repeat=2):
                assert cconj(A[j][i])==A[i][j]
                assert csum(cmul(A[i][k],A[k][j]) for k in range(2))==A[i][j]
        assert all(cadd(P[i][j],M[i][j])==identity[i][j] for i,j in product(range(2),repeat=2))
    ket={(0,0):(F(1),F(0)),(0,1):(F(0),F(0)),(1,0):(F(0),F(0)),(1,1):(q,F(0))}
    for x,y,a,b in product(xs,xs,(-1,1),(-1,1)):
        P=pauli(x,a); M=pauli(y,b)
        terms=[]
        for i,j,k,l in product(range(2),repeat=4):
            terms.append(cmul(cmul(cmul(cconj(ket[i,j]),P[i][k]),M[j][l]),ket[k,l]))
        raw=csum(terms)
        expected=(1+a*s*x[2]+b*s*y[2]+a*b*(t*x[0]*y[0]-t*x[1]*y[1]+x[2]*y[2]))/4
        assert raw[1]==0 and raw[0]/(1+q*q)==expected


def witness(q, max_grid):
    assert 0 < q < 1
    s=(1-q*q)/(1+q*q); t=2*q/(1+q*q)
    L=(1-s)/2
    assert s*s+t*t==1 and L==q*q/(1+q*q)
    m=int(16/(s*L))+1
    assert m>16/(s*L)
    N=1
    while 4*(2*m+1)*(q*q)**N >= L/2:
        N+=1
    assert 2*m*(2*N+1) <= max_grid, "requested exact grid exceeds safety budget"
    w=azimuth(m)
    h,u=zip(*(lat(q**i) for i in range(-N,N+1)))
    assert all(h[i]**2+u[i]**2==1 and u[i]>0 for i in range(2*N+1))
    assert all(h[i]==-h[2*N-i] and u[i]==u[2*N-i] for i in range(2*N+1))
    for i in range(2*N):
        assert 1+s*(h[i]-h[i+1])-h[i]*h[i+1]-t*u[i]*u[i+1]==0
        assert s*u[i]*u[i+1]==t*(h[i+1]-h[i])
    physical_check(q,s,t,h,u,w)
    defects=[1-dot(w[j],w[j+1]) for j in range(2*m)]
    assert all(0<=d<=F(2,m*m) for d in defects)
    A=sum(defects)
    S=sum(u[i]*u[i+1] for i in range(2*N))
    assert S==t*(h[-1]-h[0])/s
    R=t*S*A+2*(2*m+1)*(1-h[-1])
    upper=8/(s*m)+4*(2*m+1)*(q*q)**N
    assert 0<=R<=upper<L
    print("All finite exact wiring/cycle and rational geometry checks passed.")
    print(f"q={q}, s={s}, N={N}, m={m}")
    print(f"Alice settings={2*m*(N+1)}, Bob settings={2*m*N+1}")
    print(f"Left side L={L}; exact strict gap positive: {L-R>0}")
    print(f"For scale only: R≈{float(R):.12g}, L−R≈{float(L-R):.12g}")


if __name__ == "__main__":
    parser=ArgumentParser()
    parser.add_argument("--q", default="3/4", help="rational Schmidt ratio in (0,1)")
    parser.add_argument("--max-grid", type=int, default=200000)
    args=parser.parse_args()
    type_graph()
    witness(F(args.q), args.max_grid)
