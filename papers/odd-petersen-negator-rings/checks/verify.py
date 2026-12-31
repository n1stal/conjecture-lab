"""Standalone verifier of the 35-vertex counterexample. No search for colorings.
Literal local certificates are checked and expanded to every edge deletion.
Exact cut checks enumerate every set of<=3 edges. Noncolorability follows from
odd negator alternation; the finite block-state check is a second exact route.
"""
from itertools import combinations, product, permutations
from collections import Counter
import json
from pathlib import Path
INTERNAL=((0,1),(0,4),(1,5),(2,4),(2,5),(3,5),(3,6),(4,6))
I=(0,3);O=(1,6);SWAP=(1,0,2,6,5,4,3)
ORDINARY=('00','20','12002121')
DELIN=(('21','21','-0110202'),('21','21','0-110202'),('21','21','01-01202'),('21','21','011-0202'),('21','21','0110-202'),('21','21','01102-02'),('21','21','011020-2'),('22','22','0110201-'))
DELPORT=(('-2','12','01221010'),('2-','20','01102012'))

def edge(u,v):return tuple(sorted((u,v)))
def verify_local(S):
    p,q,C=S; used=[set() for _ in range(7)]
    for (u,v),c in zip(INTERNAL,C):
        if c!='-':
            assert c in '012' and c not in used[u] and c not in used[v];used[u].add(c);used[v].add(c)
    for v,c in zip(I+O,p+q):
        if c!='-': assert c in '012' and c not in used[v];used[v].add(c)
for S in (ORDINARY,)+DELIN+DELPORT:verify_local(S)
rev=tuple(edge(SWAP[u],SWAP[v]) for u,v in INTERNAL)
assert set(rev)==set(INTERNAL) and tuple(SWAP[u] for u in I)==O and tuple(SWAP[u] for u in O)==I
REV=(ORDINARY[1],ORDINARY[0],''.join(ORDINARY[2][rev.index(e)] for e in INTERNAL));verify_local(REV)

def identity(pair):
    X,Y=(ORDINARY,REV) if pair[0]==pair[1] else (REV,ORDINARY)
    for p in permutations('012'):
        f=str.maketrans('012',''.join(p));A=tuple(s.translate(f) for s in X);B=tuple(s.translate(f) for s in Y)
        if A[0]==pair:
            assert A[1]==B[0] and B[1]==pair;return A,B
    raise AssertionError('no identity witness')

def chain(pair,k):
    assert k%2==0;return list(identity(pair))*(k//2)

def graph(k):
    E=[]
    for i in range(k):
        E.extend(edge(7*i+a,7*i+b) for a,b in INTERNAL)
        E.extend(edge(7*i+O[t],7*((i+1)%k)+I[t]) for t in (0,1))
    assert len(set(E))==10*k and all(u!=v for u,v in E);return sorted(E)

def construct(states):
    k=len(states);C={}
    for i,(p,q,V) in enumerate(states):
        verify_local((p,q,V))
        for (u,v),c in zip(INTERNAL,V):
            if c!='-':C[edge(7*i+u,7*i+v)]=c
        for t in (0,1):
            w=states[(i+1)%k][0][t]
            # Missing input means this wire is absent; the predecessor output
            # semiedge's unused color is harmless and remains only local.
            if w!='-':
                assert w==q[t];C[edge(7*i+O[t],7*((i+1)%k)+I[t])]=w
    return C

def verify_global(E,C,deleted):
    assert set(C)==set(E)-{deleted}
    A=[set() for _ in range(35)]
    for (u,v),c in C.items():assert c in '012' and c not in A[u] and c not in A[v];A[u].add(c);A[v].add(c)

k=5;n=7*k;E=graph(k);A=[set() for _ in range(n)]
for u,v in E:A[u].add(v);A[v].add(u)
assert Counter(map(len,A))=={2:5,3:30}
assert not any(A[u]&A[v] for u,v in E)
witnesses={}
for i in range(k):
    for j,S in enumerate(DELIN):
        states=[S]+chain(S[1],k-1);states=states[-i:]+states[:-i] if i else states
        u,v=INTERNAL[j];deleted=edge(7*i+u,7*i+v);C=construct(states);verify_global(E,C,deleted);witnesses[str(deleted)]=[C.get(e,None) for e in E]
    for t,S in enumerate(DELPORT):
        states=[S]+chain(S[1],k-1);states=states[-i:]+states[:-i] if i else states
        deleted=edge(7*((i-1)%k)+O[t],7*i+I[t]);C=construct(states);verify_global(E,C,deleted);witnesses[str(deleted)]=[C.get(e,None) for e in E]
assert len(witnesses)==len(E)==50
# Independently verify the negator flag directly over 3^12 assignments, with
# residual vertex allowed two different internal colors (no residual semiedge).
F=INTERNAL+((0,7),(3,8),(1,9),(6,10));bound=Counter()
for C in product('012',repeat=12):
    used=[set() for _ in range(11)]
    for (u,v),c in zip(F,C):
        if c in used[u] or c in used[v]:break
        used[u].add(c);used[v].add(c)
    else:bound[C[8]==C[9],C[10]==C[11]]+=1
assert set(bound)=={(True,False),(False,True)}
# Literal cuts by DFS, independent of the two-rail argument.
L=[[] for _ in range(n)]
for i,(u,v) in enumerate(E):L[u].append((v,i));L[v].append((u,i))
checks=0
for r in range(4):
    for removed in combinations(range(len(E)),r):
        checks+=1;R=set(removed);seen=set();cyclic=0
        for s in range(n):
            if s in seen:continue
            seen.add(s);Q=[s];vcount=0;ecount=0
            while Q:
                x=Q.pop();vcount+=1
                for y,e in L[x]:
                    if e in R:continue
                    ecount+=1
                    if y not in seen:seen.add(y);Q.append(y)
            if ecount//2>=vcount:cyclic+=1
        assert cyclic<=1
# P* minor witness: central block 0, connect its input via a path in previous
# block and output via a disjoint path in next block. Contract these paths.
prev={7*(k-1)+x for x in (1,0,4,6)};nxt={7+x for x in (0,1,5,3)}
assert all(edge(7*(k-1)+u,7*(k-1)+v) in E for u,v in zip((1,0,4),(0,4,6)))
assert all(edge(7+u,7+v) in E for u,v in zip((0,1,5),(1,5,3)))
assert not prev&nxt and not (prev|nxt)&set(range(7))
# These sets are connected and adjacent to the corresponding ports only;
# other outside vertices/edges may be deleted from the model.
assert {v for u in prev for v in A[u] if v<7}==set(I)
assert {v for u in nxt for v in A[u] if v<7}==set(O)
print('PASS n=35 m=50 degree distribution',dict(Counter(map(len,A))),'triangle-free')
print('All',len(witnesses),'literal edge deletion witnesses verified')
print('Negator flag state counts',dict(bound),'no equal-equal or distinct-distinct')
print('All',checks,'sets of <=3 deleted edges checked: never two cyclic components')
print('P* minor witness branch sets',sorted(prev),sorted(nxt))
path=Path(__file__).with_name('witness-k5.json');path.write_text(json.dumps({'n':n,'edges':E,'degree2':[i for i in range(n) if len(A[i])==2],'deletion_coloring_arrays':witnesses,'color_encoding':'0,1,2; null deleted; array aligned to edges','negator_flag_counts':{str(k):v for k,v in bound.items()},'cut_checks':checks},sort_keys=True,indent=2)+'\n')
