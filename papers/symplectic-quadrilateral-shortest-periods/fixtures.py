"""Independent finite fixtures: solve all cyclic determinant equations simultaneously."""
from fractions import Fraction as Q
from itertools import product
import sympy as sp

def cross(p,q): return p[0]*q[1]-p[1]*q[0]
def sub(p,q): return (p[0]-q[0],p[1]-q[1])
def sides(a,b):
    p=[(0,0),(1,0),(a,b),(0,1)]
    return p,[sub(p[(i+1)%4],p[i]) for i in range(4)]
def solve(P,E,w):
    n=len(w); M=sp.zeros(n);c=sp.zeros(n,1)
    for i in range(n):
        x,y,z=w[i],w[(i+1)%n],w[(i+2)%n]
        M[i,i]-=cross(E[x],E[y]);M[i,(i+2)%n]+=cross(E[z],E[y]);c[i]=cross(sub(P[x],P[z]),E[y])
    v=sp.linsolve((M,c)); assert v and v!=sp.EmptySet,(w,v)
    s=list(next(iter(v))); assert not any(t.free_symbols for t in s),(w,s)
    return s

def passes(P,E,w,s):
    if not all(0<t<1 for t in s):return False
    p=[tuple(q+u*d for q,d in zip(P[i],E[i])) for i,u in zip(w,s)]
    return all(cross(sub(p[(j+2)%len(w)],p[j]),E[w[(j+1)%len(w)]])==0 for j in range(len(w)))

def closed(E,n):
    def grow(w):
        if len(w)==n:
            if cross(E[w[-1]],E[w[0]])>0 and w==min(w[k:]+w[:k] for k in range(n)):yield w
            return
        for i in range(4):
            if cross(E[w[-1]],E[i])>0:yield from grow(w+(i,))
    for i in range(4):yield from grow((i,))

def minimum(a,b,d):
    P,E=sides(a,b)
    for n in range(1,d+1):
        wins=[]
        for w in closed(E,n):
            s=solve(P,E,w)
            if passes(P,E,w,s):wins.append(w)
        if wins:
            assert n==d,(n,d)
            return ''.join(map(str,wins[0]))
    raise AssertionError('no winner')
for a,b,d in [(2,4,3),(2,2,6),(2,Q(5,2),6),(Q(3,2),Q(5,2),7),(2,3,10),(3,4,9)]:
    print('independent pin',a,b,d,minimum(a,b,d))
P,E=sides(2,3);w=tuple(map(int,'2012312301'));s=solve(P,E,w);assert passes(P,E,w,s)
s[0]+=sp.Rational(1,100);assert not passes(P,E,w,s);print('one-coordinate corruption rejected')
P,E=sides(Q(11,4),Q(14,3));w=tuple(map(int,'012012012312012012312012012312'));s=solve(P,E,w)
assert passes(P,E,w,s) and min(s+[1-z for z in s])==sp.Rational(1,33);print('30 simultaneous equations, midpoint slack 1/33')
for t in (Q(3,2),Q(2),Q(11,2),Q(17)):
    # t=L/(L-l); solve and return at the trapezoid section center.
    b=t/(t-1); k=b-1; x=(1+t%1)/2; u,h=1-x,k*x; v,z=1-h/k,1+k*u; N=3
    while z>k:z-=k;N+=4
    assert (u,h)==(v,z) and N==4*(t//1)-1
    print('trapezoid center',t,'geometric period',N)

