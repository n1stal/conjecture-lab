"""Finite exact arithmetic controls; no paper implementation imported."""
from itertools import product, permutations, combinations
from math import prod
from fractions import Fraction
from collections import Counter

def pmask(s): return sum(1<<j for j in set(s))
def members(s): return [i for i in range(s.bit_length()) if (s>>i)&1]
def imgs(a,F,q): # literal dynamic Minkowski, not stored supports
    s={0}
    for c in F:s={(x+c*y)%q for x in s for y in a}
    return pmask(s)
def zeta(table,q):
    ret=table.copy()
    for i in range(q):
        bit=1<<i
        for j in range(len(ret)):
            if j&bit: ret[j]|=ret[j^bit]
    return ret
def r2(q,FS,holes):
    n=2**q; un=n-1
    arrays=[]; forbidden_all=set(); fullH=set(); Fjs=[]
    for F,T in zip(FS,holes):
        sup=[set() for _ in range(q)]
        tab=[0]*n
        for x in product(range(q),repeat=len(F)):
            m=pmask(x); t=sum(a*b for a,b in zip(F,x))%q
            sup[t].add(m); tab[m]|=1<<t
        for t in T:forbidden_all.update(sup[t])
        if T:
            fullH.update(m for t in T for m in sup[t] if m.bit_count()==len(F))
        Fjs.append(sup)
        arr=zeta(tab,q); arrays.append(arr)
        # independent all-subset comparison to Minkowski sequence
        for a,b in enumerate(arr):assert imgs(members(a),F,q)==b
    ht=list(map(pmask,holes))
    E=[a for a in range(n) if all((t&arr[a])==0 for t,arr in zip(ht,arrays))]
    ok=[a for a in E if all(arr[a]==(un^t) for arr,t in zip(arrays,ht))]
    # p=1/3; integer sample weights
    def weight(a):return 2**(q-a.bit_count())
    PE=Fraction(sum(weight(a) for a in E),3**q)
    lower=prod(1-Fraction(1,3**S.bit_count()) for S in forbidden_all)
    assert PE>=lower
    evchecks=0
    for i,(F,T,js) in enumerate(zip(FS,holes,Fjs)):
        for t in set(range(q))-set(T):
            J={m for m in js[t] if m.bit_count()==len(F)}
            # E & target missed subset of joint full-edge avoidance; verify pointwise from E miss and bound conditional with exact probabilities.
            U=J|fullH
            joint=sum(weight(a) for a in E if not (arrays[i][a] & (1<<t)))
            us=[0]*n
            for m in U:us[m]=1
            ua=zeta(us,q); pu=sum(weight(a) for a in range(n) if not ua[a])
            assert joint<=pu
            assert Fraction(joint,3**q)/PE <= Fraction(pu,3**q)/lower
            evchecks+=1
    print('q',q,'forms',FS,'holes',holes,'direct mask comparisons',n*len(FS),'conditional checks',evchecks,'E',len(E),'weighted P(E)',PE,'complete',len(ok),'first C',members(ok[0]) if ok else None)
    return arrays,ok
if __name__=='__main__':
    forms=((1,1,-2),(1,2,-1),(1,2,3))
    out,A=r2(11,forms,((),(1,10),()))
    out,B=r2(13,forms,((),(1,12),()))
    diff,ok=r2(11,((1,-1),),((1,),));assert not ok
    zer,ok=r2(11,((1,-1,-1,1),),((0,),));assert not ok
    _,ok=r2(7,((1,2,4),),((1,6),));assert not ok
    # finite-prime accidental scalar, not rational centrally-symmetric
    assert {2*x%7 for x in (1,2,4)}=={1,2,4}
    # non-symmetric holes and a zero hole (legal outside paper's conservative formulation)
    _,ok=r2(13,((1,2,3),),((0,1),))
    assert not A and not B # finite inadmissibility is consistent with the asymptotic theorem
    forms=((1,1,1),(1,1,2),(1,1,-2),(1,2,3))
    A=[pmask((0,2,3))];B=[pmask((0,3,5,7))]
    for q,a in ((11,A[0]),(17,B[0])):
        assert [((1<<q)-1)^imgs(members(a),f,q) for f in forms] == [pmask([1,q-1]),0,0,0]
    ms=11*17; C=[c for c in range(ms) if c%11 in members(A[0]) and c%17 in members(B[0])]
    for i,F in enumerate(forms):
        L={sum(c*x for c,x in zip(F,X)) for X in product(C,repeat=len(F))}
        proj={x%ms for x in L}
        proj2={(u,v) for u in members(imgs(members(A[0]),F,11)) for v in members(imgs(members(B[0]),F,17))}
        assert {(x%11,x%17) for x in proj}==proj2
        span=max(L)-min(L); U=sum(map(abs,F))
        assert span<=U*(ms-1) and len(proj)<=len(L)<=(U+1)*len(proj)
        print('CRT',F,'|images| mod q1, mod q2, mod product, actual integer:',*[imgs(members(a),F,q).bit_count() for a,q in ((A[0],11),(B[0],17))],len(proj),len(L),'diameter',span)
    print('PASS')
