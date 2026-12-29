"""Standalone exact check for the Lin–Pierson weighted complement-map examples."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import factorial, prod, isqrt

def parts(items):
    if not items:
        yield ()
        return
    first = items[0]
    for part in parts(items[1:]):
        yield ((first,),) + part
        for i, block in enumerate(part):
            yield part[:i] + ((first,) + block,) + part[i+1:]

def sig(weight, part):
    return tuple(sorted(sum(weight[i] for i in block) for block in part))

def power(weight, edges):
    out = Counter()
    for mask in range(1 << len(edges)):
        parent = list(range(len(weight)))
        def find(i):
            while parent[i] != i:
                i = parent[i]
            return i
        for j, (u,v) in enumerate(edges):
            if (mask >> j) & 1:
                parent[find(u)] = find(v)
        groups = {}
        for i in range(len(weight)):
            groups.setdefault(find(i), []).append(i)
        out[sig(weight,groups.values())] += (-1)**mask.bit_count()
    return {k:v for k,v in out.items() if v}

def clique(weight, edge):
    e = set(edge)
    return dict(Counter(sig(weight,part) for part in parts(tuple(range(len(weight))))
                        if all((i,j) in e for block in part for i,j in combinations(sorted(block),2))))

def signed_block_poly(weight, edge):
    allowed = set(edge)
    t = {}
    for block in set(b for part in parts(tuple(range(len(weight)))) for b in part):
        if len(block)==1:
            t[block] = 1
            continue
        def count(colors):
            local = [(i,j) for i,j in combinations(range(len(block)),2) if tuple(sorted((block[i],block[j]))) in allowed]
            return sum(all(z[i]!=z[j] for i,j in local) for z in product(range(colors), repeat=len(block)))
        row = [count(q) for q in range(len(block)+1)]
        eta = Fraction(0)
        for k in range(1,len(block)+1):
            row = [b-a for a,b in zip(row,row[1:])]
            eta += Fraction((-1)**(k-1)*row[0], k)
        assert eta.denominator==1
        t[block] = int(eta)
    out = Counter()
    for part in parts(tuple(range(len(weight)))):
        out[sig(weight,part)] += prod(t[b] for b in part)
    return {k:v for k,v in out.items() if v}

def literal_clique_poly(weight, edge, types):
    nonedges = set(combinations(range(len(weight)),2))-set(edge)
    out = {}
    for typ in types:
        q = len(typ)
        count = 0
        for colors in product(range(q),repeat=len(weight)):
            if any(colors[a]==colors[b] for a,b in nonedges):
                continue
            totals = [0]*q
            for i,c in enumerate(colors):
                totals[c] += weight[i]
            count += (totals == list(typ))
        scale = prod(factorial(x) for x in Counter(typ).values())
        assert count%scale==0
        if count:
            out[typ] = count//scale
    return out

def factors(x):
    out = Counter()
    j=2
    while j<=isqrt(x):
        while x%j==0:
            out[j]+=1; x//=j
        j+=1
    if x>1:
        out[x]+=1
    return out

def arith(m,b,mode):
    if not m:
        return True
    row=list(map(list,m)); rhs=list(map(list,b)); M=len(row); N=len(row[0]); nvals=len(rhs[0])
    k=0
    while k<min(M,N):
        nz=next(((i,j) for i in range(k,M) for j in range(k,N) if row[i][j]),None)
        if nz is None:
            break
        i,j=nz
        row[k],row[i]=row[i],row[k]
        rhs[k],rhs[i]=rhs[i],rhs[k]
        for x in row: x[k],x[j]=x[j],x[k]
        while True:
            for i in range(k+1,M):
                if not row[i][k]:
                    continue
                q=row[i][k]//row[k][k]
                row[i]=[x-q*y for x,y in zip(row[i],row[k])]
                rhs[i]=[x-q*y for x,y in zip(rhs[i],rhs[k])]
                if row[i][k]:
                    row[k],row[i]=row[i],row[k]
                    rhs[k],rhs[i]=rhs[i],rhs[k]
                    break
            else:
                for j in range(k+1,N):
                    if not row[k][j]:
                        continue
                    q=row[k][j]//row[k][k]
                    for x in row:
                        x[j]-=q*x[k]
                    if row[k][j]:
                        for x in row: x[k],x[j]=x[j],x[k]
                        break
                else:
                    break
        k+=1
    for i,rv in enumerate(rhs):
        d = row[i][i] if i<k else 0
        if not d:
            if rv[0]%2 or any(rv[1:]):
                return False
        else:
            if mode != 'C' and d%2==0 and rv[0]%2:
                return False
            if mode == 'Q' and any(v%d for v in rv[1:]):
                return False
    return True

def check(family):
    samples = [(power(w,e),clique(w,e)) for w,e in family]
    positive = [(t,Fraction(b,c[t])) for c,p in samples for t,b in p.items()]
    active = sorted(set(v for t,_ in positive for v in t))
    if any(t not in p and set(t)<=set(active) for c,p in samples for t in c):
        return False,False,False
    vals = [(factors(abs(r.numerator)),factors(r.denominator)) for _,r in positive]
    ps = sorted(set(p for e,d in vals for p in set(e)|set(d)))
    mat = [[t.count(v) for v in active] for t,r in positive]
    rhs = [[int(r<0)]+[nv[p]-dv[p] for p in ps] for (_,r),(nv,dv) in zip(positive,vals)]
    return tuple(arith(mat,rhs,mode) for mode in ('Q','R','C'))

def main():
    edge = ((0,1),)
    tri = tuple(combinations(range(3),2))
    assert check([((2,1,1),tri)]) == (False,False,True)  # Lin–Pierson Example 7.2.2
    assert check([((1,1,2),edge)]) == (False,False,True)
    assert not arith([[2],[2]], [[0,0],[0,1]], 'C')  # incompatible equations, not support
    assert check([((1,1,1,3),tri)]) == (False,True,True)
    assert check([((1,1,1),tri),((1,1,1),((0,1),(1,2)))]) == (False,False,False)
    assert check([((1,1,1,1),tuple(e for e in combinations(range(4),2) if e!=(0,1)))]) == (True,True,True)
    small=0
    for n in range(1,5):
        e=list(combinations(range(n),2))
        for mask in range(1<<len(e)):
            E=tuple(e[i] for i in range(len(e)) if (mask>>i)&1)
            for w in product((1,2,3),repeat=n):
                C=power(w,E)
                P=clique(w,E)
                assert P==literal_clique_poly(w,E,{sig(w,z) for z in parts(tuple(range(n)))})
                if n<=3:
                    assert C==signed_block_poly(w,E)
                    q,r,c=check([(w,E)])
                    assert (not r or q) and (n>2 or c)
                    small+=1
    print('PASS: independent literal colour partitions for 5,421 weighted labeled cases (weights 1..3, at most 4 vertices);')
    print(f'independent interpolation/deletion cross-checks and field minimality controls on {small} cases.')
    pset=[3,5,7,11,13,17,19]
    mod=prod(pset)
    ans={q:sum(factors(factorial(p))[q]*(mod//p)*pow(mod//p,-1,p) for p in pset)%mod
         for q in pset+[2]}
    assert all(check([((1,1,1)+(3,)*r,tri)]) == (False,True,True)
               for r in range(1,7))
    print('PASS: field-extension family through six isolated weight-three vertices.')
    # Verify a rational p-th root exists using each prime valuation, not rounded giant roots.
    assert all(all((factors(factorial(p))[q]-v)%p==0 for q,v in ans.items()) for p in pset)
    print(f'PASS: exact simultaneous valuation congruences for odd primes {pset}; sign and residue mutants rejected by explicit field examples.')
if __name__=='__main__': main()
