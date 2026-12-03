#!/usr/bin/env python3
"""Rational 2d proof for a relaxed *actual* arc entropy kernel.
No derivative in two dimensions; exact formula or two-dimensional vector CS.
"""
from fractions import Fraction as F
from functools import lru_cache
import json,hashlib
from pathlib import Path
import rational_native as n
from rational_scalar_gates import dxr,cn
q=n.q;Q=n.qL
eps=n.cn(1,1250);rt=n.sqrt(n.tau)
# (a,b,geometry,amplitude). Exact values at all breakpoints are covered by at least one incident interval.
pieces=[(F(0),F(2,5),'b','b'),(F(2,5),F(1,2),'x','c'),(F(1,2),F(57,100),'o','c'),(F(57,100),F(139,200),'o','o'),(F(139,200),F(7,8),'b','b'),(F(7,8),F(1),'b','b')]
def point(a,b):return(a[0],b[1])
@lru_cache(None)
def vector(l,r,p):
    g,k=pieces[p][2:]
    lo,hi=cn(l),cn(r);x=point(lo,hi);xy=n.mul(x,n.sub(n.I,x))
    u=point(n.diag(lo),n.diag(hi));u=n.clip(u,0,n.S);hu=n.h(u)
    ph=n.clip(n.sqrt(n.div(hu,n.LN2)),0,n.S);dx=n.clip(dxr(x))
    if g=='b':f=n.mul(rt,xy)
    if g=='x':f=x
    if g=='o':f=n.sqrt(n.sub(n.HALF,n.sq(x)))
    if k=='b':A=n.mul(q,hu)
    if k=='o':A=Q
    if k=='c':
        opt=n.sqrt(n.div(n.h(n.times(n.sq(x),2)),n.LN2)) if g=='x' else n.I
        A=n.add(n.mul(q,hu),n.times(n.mul(n.mul(Q,ph),n.mul(n.cn(58,100),n.clip(n.sub(opt,ph)))),2))
    return x,f,n.sqrt(n.clip(n.sub(A,dx))),n.sqrt(dx),n.sqrt(n.clip(A)),A,dx
def gate(l,r,p,a,b,h):
    x,f,B,c,R,A,dx=vector(l,r,p); y,g,C,d,T,V,dy=vector(a,b,h)
    # An even stronger H_lower than naive endpoint bounding for circle×circle via
    # 1/2 - I = ((x-y)^2+(f-g)^2)/2 (both normalized radii sqrt(1/2)).
    J=n.clip(n.add(n.mul(x,y),n.mul(f,g)),0,n.S)
    if pieces[p][2]=='o' and pieces[h][2]=='o':
        J=n.meet(J,n.sub(n.HALF,n.mul(n.cn(1,2),n.add(n.sq(n.sub(x,y)),n.sq(n.sub(f,g))))))
    # For all others joint I also = (u+v-|vector-vector|²)/2, using diagonal bounds.
    def diagv(t,j,s):
        geo=pieces[j][2]
        if geo=='o':return n.HALF
        if geo=='x':return n.times(n.sq(t),2)
        return n.clip(point(n.diag((t[0],t[0])),n.diag((t[1],t[1]))),0,n.S)
    U=diagv(x,p,f);Y=diagv(y,h,g)
    J=n.meet(J,n.mul(n.cn(1,2),n.sub(n.add(U,Y),n.add(n.sq(n.sub(x,y)),n.sq(n.sub(f,g))))))
    # Difference of true vector directions can strengthen the product-of-norms bound.
    S=n.add(n.mul(B,C),n.mul(c,d))
    S=n.minI(S,n.mul(R,T))
    S=n.minI(S,n.mul(n.cn(1,2),n.sub(n.add(A,V),n.add(n.sq(n.sub(B,C)),n.sq(n.sub(c,d))))))
    return n.sub(n.add(n.mul(q,n.h(J)),eps),S)[0]
nodes=0
def walk(l,r,p,a,b,h,z):
    global nodes;nodes+=1
    v=gate(l,r,p,a,b,h)
    if v>=0:return 'X'
    assert z<55 and nodes<200000, (l,r,a,b,z,nodes,v)
    if r-l>=b-a:
        m=(l+r)/2;return 'L'+walk(l,m,p,a,b,h,z+1)+walk(m,r,p,a,b,h,z+1)
    m=(a+b)/2;return 'R'+walk(l,r,p,a,m,h,z+1)+walk(l,r,p,m,b,h,z+1)
def replay(s,i,l,r,p,a,b,h):
    c=s[i];i+=1
    if c=='X':
        assert gate(l,r,p,a,b,h)>=0
        return i
    if c=='L':
        m=(l+r)/2;i=replay(s,i,l,m,p,a,b,h);return replay(s,i,m,r,p,a,b,h)
    assert c=='R'
    m=(a+b)/2;i=replay(s,i,l,r,p,a,m,h);return replay(s,i,l,r,p,m,b,h)
def main():
    proof={}
    for p,(l,r,g,_) in enumerate(pieces):
        for h,(a,b,k,_) in enumerate(pieces):
            if p>h:continue
            if g==k=='b':
                proof[f'{p}:{h}']='BASE';continue
            z=walk(l,r,p,a,b,h,0)
            assert replay(z,0,l,r,p,a,b,h)==len(z)
            proof[f'{p}:{h}']=z
            print('piece',p,h,'leaves',z.count('X'),flush=True)
    f=Path(__file__).parent/'rational-arc-pair-gates.json';f.write_text(json.dumps(proof,separators=(',',':'))+'\n')
    print('AUDIT strict-rational 2D relaxed arc sound up to analytic pure baseline and Gram:',sum(s.count('X') for s in proof.values()),'leaves; hash',hashlib.sha256(f.read_bytes()).hexdigest())
if __name__=='__main__':main()
