import itertools as it, random, functools
def masks(a):
    s=a
    while True:
        yield s
        if not s: break
        s=(s-1)&a
def bits(a):
    while a:
        b=a&-a;yield b;a^=b
def problem(n,E,S):
    adj=[0]*n
    for v,w in E:adj[v]|=1<<w;adj[w]|=1<<v
    F=(1<<n)-1
    def nb(S):
        out=0
        for b in bits(S):out |=adj[b.bit_length()-1]
        return out
    @functools.lru_cache(None)
    def mm(S):
        if not S:return 0
        v=S&-S;R=S^v
        return max([mm(R)]+[1+mm(R^w) for w in bits(adj[v.bit_length()-1]&R)])
    def perfect(S):return 2*mm(S)==S.bit_count()
    nu=mm(F)
    # Independent exhaustive enumeration of all matchings, including empty.
    sizes=set()
    def oracle(R,U,s):
        if not R:
            if not (nb(U)&U) and not (U&S):sizes.add(s)
            return
        v=R&-R;R^=v
        oracle(R,U|v,s)
        for w in bits(adj[v.bit_length()-1]&R):oracle(R^w,U,s+1)
    oracle(F,0,0)
    D=sum(v for v in bits(F) if mm(F^v)==nu)
    A=nb(D)&(F^D);C=F^(D|A)
    comps=[];rest=D
    while rest:
        cc=rest&-rest
        while True:
            bigger=cc|(nb(cc)&D)
            if bigger==cc:break
            cc=bigger
        comps.append(cc);rest^=cc
    assert n-2*nu==len(comps)-A.bit_count()
    assert perfect(C) and all(perfect(B^v) for B in comps for v in bits(B))
    def decide(k):
        if k>nu:return False
        for r in range(min(k,len(comps))+1):
          for bad in it.combinations(comps,r):
            B=sum(bad);ordinary=[Q for Q in comps if Q not in bad]
            elig=[]
            for v,w in E:
                x,y=1<<v,1<<w
                if x&A and y&(A|C|B) or y&A and x&(A|C|B):elig.append((x,y))
            # Enumerate pairwise disjoint exceptional edges, bounded by 5k.
            def patterns(i=0,used=0,ee=()):
                yield used,ee
                if len(ee)==5*k:return
                for j in range(i,len(elig)):
                    x,y=elig[j]
                    if not (used&(x|y)):yield from patterns(j+1,used|x|y,ee+((x,y),))
            for used,ee in patterns():
                eAA=sum(bool(x&A and y&A) for x,y in ee)
                eAC=sum(bool((x|y)&C) for x,y in ee)
                for U in masks((A|C|B)&~used):
                    if U.bit_count()>5*k or nb(U)&U or U&S:continue
                    weights=[((Q&used)|(Q&U)).bit_count() for Q in bad]
                    if any(w<3 or w%2==0 for w in weights):continue
                    if 2*(U&A).bit_count()+(U&C).bit_count()+2*eAA+eAC+sum(w-1 for w in weights)!=2*k:continue
                    if not perfect(C&~(used|U)) or any(not perfect(Q&~(used|U)) for Q in bad):continue
                    real=list(bits(A&~(used|U)));p=len(ordinary)
                    if len(real)>p:continue
                    optional=[bool(Q&~(nb(U)|S)) for Q in ordinary]
                    edges=[sum(1<<j for j,Q in enumerate(ordinary) if nb(v)&Q) for v in real]
                    edges += [sum(1<<j for j,o in enumerate(optional) if o)]*(p-len(real))
                    def bip(i,available):
                        if i==len(edges):return True
                        return any(bip(i+1,available^z) for z in bits(edges[i]&available))
                    if bip(0,(1<<p)-1):return True
        return False
    for k in range(nu+2):
        got=decide(k);want=(bool(sizes) and nu-min(sizes)>=k)
        assert got==want,(n,E,D,A,C,k,sizes,got)
    return nu+2

rng=random.Random(7412026)
num=checks=0
for n in range(5):
    ec=list(it.combinations(range(n),2))
    for mask in range(1<<len(ec)):
        E=[e for j,e in enumerate(ec) if mask>>j&1]
        for S in range(1<<n):
            checks+=problem(n,E,S);num+=1
print('all labeled graph/required-set pairs n=0..4:',num,'thresholds:',checks)
num=checks=0
for n in range(5,10):
    for sample in range(100):
        p=rng.choice([.08,.17,.3,.5,.75,.9])
        E=[e for e in it.combinations(range(n),2) if rng.random()<p]
        S=rng.randrange(1<<n)
        checks+=problem(n,E,S);num+=1
print('seeded labeled graph/required-set cases n=5..9:',num,'thresholds:',checks)
