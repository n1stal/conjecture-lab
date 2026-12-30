"""Independent homogeneous-transfer and directed-walk certificate. Python 3, SymPy >=1.12."""
import sympy as S
from itertools import product
from functools import lru_cache
A,B,V,U=S.symbols("A B V U",real=True)
def F(v): return S.factor(v)
def X(p,q): return p[0]*q[1]-p[1]*q[0]
def sub(p,q): return tuple(x-y for x,y in zip(p,q))
@lru_cache(None)
def polys(a,b,ss):
    v=[(0,0),(1,0),(a,b),(0,1)]
    e=[sub(v[(i+1)%4],v[i]) for i in range(4)]
    w=tuple(int(c) for c in ss);n=len(w)
    T=S.eye(3); maps=[]
    for i in range(n):
        I,J,K=[w[j%n] for j in (i,i+1,i+2)]
        di=X(e[K],e[J]); k=S.cancel(X(e[I],e[J])/S.sympify(di))
        c=S.cancel(X(sub(v[I],v[K]),e[J])/S.sympify(di))
        maps.append(list(T[0,:]))
        T=(S.Matrix([[0,1,0],[k,0,c],[0,0,1]])*T).applyfunc(F)
    rhs=T[:2,2]; H=S.eye(2)-T[:2,:2]
    if F(H.det())==0: return list(T),None
    h=(H.inv()*rhs).applyfunc(F)
    return list(T),[F(row[0]*h[0]+row[1]*h[1]+row[2]) for row in maps]
def necklaces(n):
    edges=[[1],[2],[0,3],[0,1]]
    def dfs(w):
        if len(w)==n:
            if w[0] in edges[w[-1]] and min(w[i:]+w[:i] for i in range(n))==w:yield ''.join(map(str,w))
        else:
            for k in edges[w[-1]]:yield from dfs(w+(k,))
    for i in range(4):yield from dfs((i,))

def pos(q, wall=False):
    """Polynomial coefficient cone on U>0, V>0, also V=0 if wall."""
    h,k=map(S.expand,S.fraction(F(q)))
    def side(n):
        co=S.Poly(n,U,V).coeffs()
        if wall and S.expand(n.subs(V,0))==0:return 0
        if n!=0 and all(t>=0 for t in co):return 1
        if n!=0 and all(t<=0 for t in co):return -1
        return 0
    return side(h)*side(k)==1
def shape(p,a,b):
    return [F(s.subs({A:a,B:b},simultaneous=True)) for s in p]
def slacks(p):
    return [v for x in p for v in (x,1-x)]
def cyclic(w):
    return min(w[i:]+w[:i] for i in range(len(w)))
def word(k):
    return ''.join({'A':'201','B':'231','C':'2301'}[x] for x in k)
def walk():
    ns={n:list(necklaces(n)) for n in range(1,11)}
    assert list(map(len,ns.values()))==[0,0,2,1,0,3,2,1,4,4]
    labels=['A','B','C','AA','AB','BB','AC','BC','CC','AAA','AAB','ABB','BBB']
    assert {cyclic(word(k)) for k in labels}=={w for i in range(1,10) for w in ns[i]}
    ranges=[('diagonal',1+U,1+U,6,'AB'),
            ('ne',1+U,1+U+V/(1+V),6,'AB'),
            ('outer',1+U,2+U+V,3,'A'),
            ('low-wall',(1+2*U)/(1+U),(2+3*U)/(1+U),7,'AC'),
            ('wall-pin',S.Integer(2),S.Integer(3),10,'ABC'),
            ('high-wall',2+U,3+U,9,'AAB')]
    for label,a,b,minimum,hit in ranges:
        count=0
        for w in (w for i in range(1,minimum) for w in ns[i]):
            M,p=polys(A,B,w); assert p is not None
            # Formula specialization must commute with solving (nonzero closure determinant).
            dd=F((1-M[0])*(1-M[4])-M[1]*M[3])
            dd=shape([dd],a,b)[0]; assert pos(dd) or pos(-dd)
            z=slacks(shape(p,a,b))
            assert any(q==0 or pos(-q) for q in z),(label,w)
            count+=1
        M,p=polys(A,B,word(hit)); assert all(map(pos,slacks(shape(p,a,b))))
        print(label, 'minimum', minimum, 'shorter necklaces excluded',count)
    z=polys(2,3,word('ABC'))[1]
    assert list(map(str,z))==['1/2','7/9','2/3','1/6','2/3','2/3','5/6','2/3','1/3','1/9']
    assert not all(q>0 for q in slacks(polys(2,3,word('AC'))[1]))
    assert not all(q>0 for q in slacks(polys(2,3,word('AAB'))[1]))
    print('pin:',*z,'; both adjacent chamber orbits correctly rejected.')
def hyper():
    h=B**2-(A**2-A+2)*B-A+1
    for label,idx,exc,mu in [
        ('ABC',9,-h/(A**2*B),-(A-1)*(B-1)/(A+B-1)),
        ('AAC',8,h/((B-1)*(A*B+A+B-1)),-A*B/(A+B-1))]:
        M,p=polys(A,B,word(label)); z=slacks(p)
        assert F(z.pop(idx)-exc)==0 and all(pos(q,True) for q in shape(z,1+U,2+U+V))
        assert F(M[0]-mu)==0 and F(M[4]*mu-1)==0 and M[1]==M[3]==0
        assert all(word(label)!=word(label)[:i]*(len(word(label))//i) for i in (1,2,5))
        print(label,'19/19 unconditional strict inequalities; exceptional slack',exc,'multiplier',mu)
    M,_=polys(3,4,word('ABC')); assert (M[0],M[4])==(-1,-1)
    w='012012012312012012312012012312'
    assert all(w!=w[:i]*(30//i) for i in (1,2,3,5,6,10,15))
    M,p=polys(A,2+2/(A-2),w)
    assert [F(M[i]-q) for i,q in [(0,-2),(4,-S.Rational(1,2)),(2,3-A),(5,S.Rational(1,2))]]==[0]*4
    z=slacks(p)
    assert all(pos(F(s.subs(A,(S.Rational(5,2)+3*U)/(1+U)))) for s in z)
    assert min(s.subs(A,S.Rational(11,4)) for s in z)==S.Rational(1,33)
    assert any(q.subs(A,3)==0 for q in z)
    r=S.symbols('r',positive=True)
    assert F(h.subs({A:1+r-1/r,B:r+r*r},simultaneous=True))==0
    print('resonant 30: primitive word, all 60 strict; minimum midpoint slack 1/33; endpoint rejected.')
    print('known Quad: ABC multipliers (-1,-1), not hyperbolic; curve identity passed.')
if __name__=='__main__':walk(); hyper()

