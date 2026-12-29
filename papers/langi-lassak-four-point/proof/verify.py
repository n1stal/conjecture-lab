"""Standalone certifier. No package dependencies; all checks use exact integer arithmetic."""
import itertools,json,os
from fractions import Fraction as Q
from math import lcm
ratio=Q(16,13)
pairs=[(0,1),(1,2),(2,3),(0,2),(1,3),(0,3)]
faces=[(1,8,36),(4,3,32),(4,5,36)]
P=[(-8,0),(0,-1),(8,0),(5,4),(0,8),(-5,4)]
def setup(yp):
    A=[];b=[]
    def add(dic,c):a=[0]*9;[(a.__setitem__(i,v)) for i,v in dic.items()];A.append(a);b.append(c)
    for i in range(4):
        for aa,bb,cc in ((1,-8,8),(4,3,32),(4,5,40)):
            for sign in (-1,1):add({2*i:sign*aa,2*i+1:bb},cc)
    for i in range(3):add({2*i:1,2*(i+1):-1},0)
    for i,j in zip(yp,yp[1:]):add({2*i+1:1,2*j+1:-1},0)
    return A,b
def branch(yp,j,f):
    i,k=pairs[j];a,b,c=faces[f];sgn=1 if yp.index(k)>yp.index(i) else -1
    r=[0]*9;r[2*i]=a;r[2*k]=-a;r[2*i+1]=b*sgn;r[2*k+1]=-b*sgn;r[8]=c
    return r,0
def testdual(A,b,c):
    if not c or len(set(p[0] for p in c))!=len(c) or any(not(0<=i<len(A)) or n<0 or d<=0 for i,n,d in c):return False
    L=lcm(*(x[2] for x in c));u=[(i,n*(L//d)) for i,n,d in c]
    return all(sum(n*A[i][j] for i,n in u)==(L if j==8 else 0) for j in range(9)) and sum(n*b[i] for i,n in u)*ratio.denominator<=ratio.numerator*L
def geometry():
    p=P
    # Reconstruct facets and widths directly from vertices.
    fs=set()
    for (x,y),(X,Y) in zip(p,p[1:]+p[:1]):
        from math import gcd
        dx,dy=X-x,Y-y;g=gcd(abs(dy),abs(dx));a,b=dy//g,-dx//g
        assert all(a*(xx-x)+b*(yy-y)<=0 for xx,yy in p)
        w=max(a*xx+b*yy for xx,yy in p)-min(a*xx+b*yy for xx,yy in p)
        assert w%2==0
        fs.add((abs(a),abs(b),w//2))
    assert fs==set(faces) and ratio+1>0 and (ratio+1)**2<5
def main():
    geometry()
    allcert=json.load(open(os.path.join(os.path.dirname(__file__),'dual.json')));seen=set();covered=0
    for yp in itertools.permutations(range(4)):
        s=''.join(map(str,yp));rows,rhs=setup(yp)
        def dfs(pref,A,b):
            nonlocal covered
            key=s+':'+pref
            if key in allcert:
                assert testdual(A,b,allcert[key]),key;seen.add(key);covered+=3**(6-len(pref));return
            assert len(pref)<6,key
            for f in range(3):
                a,c=branch(yp,len(pref),f);dfs(pref+str(f),A+[a],b+[c])
        dfs('',rows,rhs)
    assert covered==24*3**6 and seen==set(allcert)
    print('PASS: all',covered,'branches,',len(seen),'exact upper-bound certificates: maximum <=',ratio,'< sqrt(5)-1')
if __name__=='__main__':main()
