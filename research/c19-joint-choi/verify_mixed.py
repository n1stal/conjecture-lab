#!/usr/bin/env python3
"""Exact polynomial check for the uniform mixed 2+3 rank extension."""
def add(a,b):
    return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
def scale(a,c):return [c*t for t in a]
def sub(a,b):return add(a,scale(b,-1))
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,t in enumerate(a):
        for j,u in enumerate(b):c[i+j]+=t*u
    return c
def mon(k):return [0]*k+[1]
def ps(es):
    a=[0]
    for e in es:a=add(a,mon(e))
    return a
g=[1,0,1] # q=g/x^7
B0=add(mul(ps([0,1,2]),mon(3)),mul(g,ps([0,1])))
A0=add(mul(ps([0,2,4]),mon(6)),mul(mul(g,g),ps([0,2])))
Y=add(mon(7),g)
U=add(scale(mul(B0,mon(1)),2),Y)
lhs=sub(sub(mul(A0,U),mul(mul(B0,B0),Y)),scale(mul(mul(B0,mon(6)),g),2))
rhs=mul(sub(g,mon(7)),scale(mul(mon(2),[1,0,2,0,2,0,1]),2))
assert all(v==0 for v in sub(lhs,rhs))
for L in range(1,40):
    for j,T in [(3*L,([0,3*L+1],[0,L,2*L])),(4*L,([0,L],[0,2*L,4*L+1]))]:
        E=[a+b+c for a in range(L) for b in T[0] for c in T[1]]
        assert len(E)==len(set(E))==6*L
        assert set(E)==set(range(6*L+1))-{j}
print("PASS exact mixed profile x^10C factor and illustrative factor checks")
