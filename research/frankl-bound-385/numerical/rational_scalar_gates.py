#!/usr/bin/env python3
"""Independent one-dimensional rational scalar gates, for new rational q/tau only (see endpoint proof)."""
import json,sys,hashlib
from pathlib import Path
from fractions import Fraction as F
D=Path(__file__).parent;sys.path.insert(0,str(D))
import rational_native as n
def cn(v):return n.cn(v.numerator,v.denominator)
def dxr(x):
    v=n.diagD(x)
    if x[0]<=0 or x[1]>=n.S:return v
    y=n.sub(n.I,x);mid=sum(x)//2; m=(mid,mid)
    # D' = -2(x log(1+x)+(1-x)log(1-x)).
    der=n.times(n.neg(n.add(n.mul(x,n.ln(n.add(n.I,x))),n.xlog(y))),2)
    return n.meet(v,n.add(n.diagD(m),n.mul(n.sub(x,m),der)))
L,R=F(1,16),F(4095,4096)
def realbox(a,b):
    a=cn(a);b=cn(b);return a[0],b[1]
def gate(a,b):
    x=realbox(a,b);dx=n.clip(dxr(x));h=n.h(x)
    u=n.clip((n.diag(cn(a))[0],n.diag(cn(b))[1]),0,n.S);hU=n.h(u)
    w=n.sub(n.mul(n.q,hU),dx)
    hd=n.sub(n.mul(n.add(n.mul(n.cn(1,4),x),n.mul(n.cn(7,25),h)),h),dx)
    clip=n.minI(n.sqrt(n.mul(x,h)),n.mul(n.cn(3,2),h))
    ell=n.sqrt(n.mul(n.cn(13,2),dx))
    rr=n.add(n.div(clip,n.times(n.sqrt(n.cn(167,200)),2)),n.sqrt(n.mul(n.mul(n.cn(111,40),n.q),hU)))
    tail=n.sub(rr,ell)
    return w[0], hd[0], tail[0]
def walk(a,b):
    w=gate(a,b)
    if min(w)>=0:return [[str(a),str(b),*w]]
    assert b-a>F(1,10**10),(a,b,w)
    m=(a+b)/2;return walk(a,m)+walk(m,b)
def broad(a,b):
    x=realbox(a,b);z=n.clip((n.diag(cn(a))[0],n.diag(cn(b))[1]),0,n.S)
    p=n.sqrt(n.div(n.h(z),n.LN2));return n.sub(n.add(n.mul(n.cn(4,5),p),n.cn(27,400)),n.h(x))[0]
def br(a,b):
    z=broad(a,b)
    if z>=0:return [[str(a),str(b),z]]
    assert b-a>F(1,10**9);m=(a+b)/2;return br(a,m)+br(m,b)
def nodepairs():
    import math
    T=json.loads((D/'peng-inputs.json').read_text())['response']
    out=[]
    for a in range(len(T)):
        x,f,z=F(T[a][0],200),F(T[a][1],10**7),F(T[a][2],10**7)
        assert 0<=f<=min(x,1-x) and 0<=z<=1
        for b in range(a,len(T)):
            xx,ff,zz=F(T[b][0],200),F(T[b][1],10**7),F(T[b][2],10**7)
            J=x*xx+f*ff;v=n.sub(n.h(cn(J)),n.mul(n.LN2,cn(z*zz)))[0]
            assert v>=0,(a,b,J,v)
            out.append(v)
    return {'count':len(out),'minimum':min(out)}
def main():
    # Left 0≤x≤1/16: D≤x², x²≤u≤(3/2)x²≤1/128;
    # h(x)≥4 ln(2) x ≥2.56x, h(u)≥7 ln(2) x²≥4.8x².
    # Thus W≥0; (7/25)h²≥x²; and clipped RHS ≥(.8+1.75)x≥sqrt(6.5) x.
    assert n.LN2[0]*7>=cn(F(24,5))[1] and F(23423,100000)*F(24,5)>1
    assert F(111,40)*F(23423,100000)*F(24,5) >= F(7,4)**2
    assert (F(4,5)+F(7,4))**2>=F(13,2)
    # Right y=1−x≤2^-12: D≤2ln2*y, 1.9y≤1−u≤2y≤2^-11
    # since (1-u)/y=1+x−tau*x²*y, tau≤1, x≥.999.
    # Hence h(u)≥11*1.9*ln2*y, h(x)≥12 ln2*y.
    assert F(111,40)*F(23423,100000)*11*F(19,10)>=13
    assert F(23423,100000)*11*F(19,10)>=2
    interior=walk(L,R);whole=br(F(0),F(1))
    for arr,la,ra,chk in [(interior,L,R,gate),(whole,F(0),F(1),lambda a,b:(broad(a,b),))]:
        assert F(arr[0][0])==la and F(arr[-1][1])==ra
        assert all(F(r[1])==F(s[0]) for r,s in zip(arr,arr[1:]))
        for a,b,*q in arr:assert F(a)<F(b) and tuple(q)==chk(F(a),F(b)) and min(q)>=0
    out={'weights_scale':str(n.S),'interior_all_three':interior,'whole_broad':whole,'knot':nodepairs()}
    p=D/'rational-native-gates.json';p.write_text(json.dumps(out,separators=(',',':'))+'\n')
    print('PASS: rational W>=0, sharpened D/h bound, original clipping inequality at new q,tau',len(interior),'interior leaves + two analytic tails each; broad entropy bound',len(whole),'full domain leaves; all',out['knot']['count'],'unique knot entropy pairs; sha256',hashlib.sha256(p.read_bytes()).hexdigest())
if __name__=='__main__':main()
