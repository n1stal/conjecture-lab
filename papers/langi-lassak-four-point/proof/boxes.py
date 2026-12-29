"""Rigorous continuum exclusion using integer rectangles; run: python3 boxes.py."""
from functools import lru_cache
from itertools import product,combinations
D=2**10
@lru_cache(None)
def children(p):
    x,y,s,i=p; h=s//2
    ans=[]
    for u in range(4):
        X=x+(u&1)*h;Y=y+(u>>1)*h
        def lower(a,b):return a*X+b*Y+min(0,a*h)+min(0,b*h)
        if all(lower(a,b)<=c*D for a,b,c in [(1,-8,8),(-1,-8,8),(4,3,32),(-4,3,32),(4,5,40),(-4,5,40)]):
            ans.append((X,Y,h,4*i+u))
    return ans
@lru_cache(None)
def apart(p,q):
    X=abs(p[0]-q[0])+p[2];Y=abs(p[1]-q[1])+p[2]
    return (X+8*Y)*200>=247*36*D or (4*X+3*Y)*200>=247*32*D or (4*X+5*Y)*200>=247*36*D
def run():
    root=(-8*D,-D,16*D,0); live=[(root,)*4]
    for depth in range(1,11):
        out=[]
        for old in live:
            def extend(acc):
                j=len(acc)
                if j==4:out.append(tuple(acc));return
                for c in children(old[j]):
                    if acc and acc[-1][3]>c[3]:continue
                    if all(apart(a,c) for a in acc):extend(acc+[c])
            extend([])
        live=out;print(depth,len(live),flush=True)
    assert not live
    print('PASS: no four unrestricted points at 247/200.')
if __name__=='__main__':run()
