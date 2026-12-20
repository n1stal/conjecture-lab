"""Exact certificates for Periodic planar gap sets and their optimal cell size.
Requires Python 3 and SymPy. No data downloads, floating point, or graph libraries.
"""
from itertools import combinations
from sympy import Matrix, zeros, Poly, Rational, symbols, gcd
from collections import Counter
x=symbols('x')
def edge(a,b):
    assert a!=b
    return tuple(sorted((a,b)))
def graph(pairs):
    return {edge(a,b) for a,b in pairs}
def n(E):
    return 1+max(max(e) for e in E)
def regular(E,d):
    assert len({i for e in E for i in e})==n(E)
    assert set(Counter(i for e in E for i in e).values())=={d}
def shift(E,k):
    return {(a+k,b+k) for a,b in E}
def cycle(k):return graph((j,(j+1)%k) for j in range(k))
def prism(k):
    return cycle(k)|shift(cycle(k),k)|graph((j,j+k) for j in range(k))
def anti(k):
    return prism(k)|graph((j,k+(j-1)%k) for j in range(k))
def trunc(E,v):
    a,b,c=sorted(i for e in E if v in e for i in e if i!=v)
    u=n(E)
    return {e for e in E if v not in e}|graph([(v,u),(u,u+1),(u+1,v),(a,v),(b,u),(c,u+1)])
def chi(E,ab=None,sign=1):
    m=zeros(n(E))
    for a,b in E:
        m[a,b]=m[b,a]=sign if (a,b)==ab else 1
    return Poly(m.charpoly(x).as_expr(),x)
P=[]
for k,vs,ab in [(6,[11,8,12],(5,11)),(7,[0],(7,15)),(0,[1,0],(2,3))]:
    E=prism(k) if k else graph(combinations(range(4),2))
    for v in vs:E=trunc(E,v)
    regular(E,3); assert ab in E
    P.append([chi(E,ab,s) for s in [1,-1]])
def check_gap(pair,a,b):
    assert all(p.eval(a)*p.eval(b)!=0 and p.count_roots(a,b)==0 for p in pair)
    assert pair[0].eval(a)*pair[1].eval(a)>0
ends=[-300,-244,-189,-176,-148,-103,-51,17,34,36,68,97,105,148,191,265]
which=[2,1,2,0,1,0,2,0,1,0,2,0,1,0,2]
for a,b,i in zip(ends,ends[1:],which):
    check_gap(P[i],Rational(a,100),Rational(b,100))
print('15 closed rational subintervals certified: [-3,2.65].')
anti7=[chi(anti(7),(0,7),s) for s in [1,-1]]
assert [p.eval(-2) for p in anti7]==[12,16]
check_gap(anti7,Rational(-21,10),Rational(-19,10))
assert [chi(anti(5),(0,1),s).eval(-2) for s in (1,-1)]==[12,-4]
print('Quartic antiprism PASS; false 5-antiprism control rejected.')
def ico():
    return anti(5)|graph([(i,10) for i in range(5)]+[(i+5,11) for i in range(5)])
def snub():
    faces=[[0,1,2,3]]+[[(i+1)%4,i,4] for i in range(4)]
    D=[(f[i],f[(i+1)%len(f)]) for f in faces for i in range(len(f))]
    forward=[]
    for f in faces:
        p=len(forward)
        forward.extend(p+(i+1)%len(f) for i in range(len(f)))
    rev=[D.index((v,u)) for u,v in D]
    return graph((i,j) for i in range(len(D)) for j in (forward[i],forward[rev[i]],rev[i]))
def root(F):
    regular(F,5); u,v=0,1; assert (u,v) in F
    m=n(F);e=F-{(u,v)}
    return e|shift(e,m)|graph((i,2*m) for i in (0,1,m,m+1))
def detmod(E,nv,z,p):
    A=[[z*int(i==j) for j in range(nv)] for i in range(nv)]
    for i,j in E:
        if max(i,j)<nv:A[i][j]=A[j][i]=p-1
    acc=1
    for j in range(nv):
        k=next((k for k in range(j,nv) if A[k][j]%p),None)
        if k is None:return 0
        if k!=j:A[k],A[j]=A[j],A[k];acc=-acc
        a=A[j][j]%p;acc=acc*a%p;iv=pow(a,-1,p)
        for k in range(j+1,nv):
            c=A[k][j]*iv%p
            if c:
                for h in range(j+1,nv):A[k][h]=(A[k][h]-c*A[j][h])%p
    return acc%p
def interp(E,p):
    m=n(E);degree=2*m+1;tab=[]
    for i in range(degree+1):
        a,b=detmod(E,m,i,p),detmod(E,m-1,i,p)
        tab.append(((i-4)*a-b)*a%p)
    ans=Poly(0,x,modulus=p);term=Poly(1,x,modulus=p)
    for i in range(degree+1):
        ans+=tab[0]*term
        tab=[(v-u)%p for u,v in zip(tab,tab[1:])]
        term=term*Poly(x-i,x,modulus=p)*pow(i+1,-1,p)
    assert ans.degree()==degree and ans.LC()==1
    return ans
p=101
L=[interp(root(F),p) for F in (ico(),snub())]
assert [h.degree() for h in L]==[51,67]
G=gcd(*L)
assert G==Poly(x-5,x,modulus=p)
assert gcd(L[0],L[0]).degree()==51
print('Independent direct interpolation, prime',p,': degrees 51,67, gcd x-5, duplicate control fails.')
# Verify the stretch transfer rationally on two distinct lengths and an irregular
# finite test eigen-parameter: eliminate all new chain+decoration vertices.
def stretch(B,k):
    cur=n(B);E=set()
    for a,b in sorted(B):
        prev=a
        for j in range(k-1):
            t=cur;cur+=6
            # t is a path vertex; root t+5 subdivides edge 01 of K4(t+1..t+4)
            E.add(edge(prev,t));prev=t
            E|=graph(combinations(range(t+1,t+5),2))-{(t+1,t+2)}
            E|=graph([(t+1,t+5),(t+2,t+5),(t,t+5)])
        E.add(edge(prev,b))
    return E
def adjacency(E):
    a=zeros(n(E))
    for u,v in E:a[u,v]=a[v,u]=1
    return a
if __name__=='__main__':
    J=graph(combinations(range(4),2))-{(0,1)}|graph([(0,4),(1,4)])
    M=adjacency(J);I=Matrix.eye
    for z in [Rational(29,10),Rational(31,10)]:
        resp=(z*I(5)-M).inv()[4,4];y=z-resp
        for k in [2,3]:
            # One edge with endpoint values 1,0; verify affine coefficients
            nn=k-1;D=y*I(nn)
            for i in range(nn-1):D[i+1,i]=D[i,i+1]=-1
            g=D.inv();U=1 if k==1 else y;Uprev=1
            for j in range(1,k-1):U,Uprev=y*U-Uprev,U
            assert g[0,0]==Uprev/U and g[0,-1]==1/U
        # gadget root deficiency and derivative
    assert (3*I(5)-M).inv()[:,4]==Matrix.ones(5,1)
    K4=graph(combinations(range(4),2))
    for k in [2,3]:
        E=stretch(K4,k);regular(E,3);assert n(E)==4+36*(k-1)
    print('Decorated subdivision: rational 2x2 transfer and degree/count checks pass.')

# R4 independent nontrivial-phase check for the decorated-path transfer.
# New fixtures (p=1009, z=3,17) are not finite-cover phase zero. Laurent
# identities specialize over any field away from the listed divisors.
def r4_checks():
    from itertools import combinations as pairs
    p=1009
    disjoint=list(pairs(range(4),2))
    edgevol=(1,3)
    J=[e for e in disjoint if e!=(0,1)]+[(0,4),(1,4)]
    def det(M):
        n=len(M); s=1
        for j in range(n):
            i=next((i for i in range(j,n) if M[i][j]%p),None)
            if i is None:return 0
            if i!=j:M[i],M[j]=M[j],M[i];s=-s
            h=M[j][j]%p;s=s*h%p
            coeff=pow(h,-1,p)
            for i in range(j+1,n):
                c=M[i][j]*coeff%p
                if c:
                    for l in range(j,n):M[i][l]=(M[i][l]-c*M[j][l])%p
        return s%p
    def load(n,edges,x):
        M=[[0]*n for _ in range(n)]
        for i in range(n):M[i][i]=x%p
        for a,b,w in edges:
            M[a][b]=(M[a][b]-w)%p
            M[b][a]=(M[b][a]-pow(w,-1,p))%p
        return det(M)
    checks=bad=0; samples=[]
    for x in (11,23):
        D=load(5,[(a,b,1) for a,b in J],x)
        E=load(4,[(a,b,1) for a,b in J if b!=4],x)
        assert D
        y=(x-E*pow(D,-1,p))%p
        for k in (2,3,4,5):
            V=[1,y]
            while len(V)<k:V.append((y*V[-1]-V[-2])%p)
            u,v=V[k-1],V[k-2];assert u
            phi=(x*u-3*v)%p
            for z in (3,17):
                n=4;data=[]
                for a,b in disjoint:
                    last=a;w=z if (a,b)==edgevol else 1
                    for j in range(1,k):
                        h=n;n+=6
                        data.append((last,h,1));data.append((h,h+5,1))
                        data.extend((h+1+i,h+1+j,1) for i,j in J)
                        last=h
                    data.append((last,b,w))
                actual=load(n,data,x)
                pref=pow(D,6*(k-1),p)*pow(u,2,p)%p
                base=[(a,b,z if (a,b)==edgevol else 1) for a,b in disjoint]
                expected=pref*load(4,base,phi)%p
                assert expected==actual
                bad+=int(pref*load(4,base,(phi+1)%p)%p!=actual)
                checks+=1;samples.append(actual)
    assert checks==16 and bad==16
    print('Nontrivial phase: 16/16 direct determinant matches; 16/16 shifted-energy controls rejected.')
    print('Residues mod 1009:',samples)
if __name__=='__main__': r4_checks()
