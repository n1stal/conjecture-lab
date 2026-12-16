#!/usr/bin/env python3
"""A universal Hamming array with one global occurrence of symbol 2.

python3 rainbow-universal.py                 deterministic regression suite
python3 rainbow-universal.py 21              print the first 21 x 210 corner
python3 rainbow-universal.py 21 222          print the first 21 x 222 corner

Column 1 is the least significant bit internally; output is in reading
order, left to right. No optimizer, files or third-party packages required.
"""
from itertools import combinations
import sys
if not __debug__:
    raise RuntimeError("Run without -O: assertions are part of these tests.")

# Hex masks for rows 3,...,15 in a 128-position seed.
SEED = [0,0,0]+[int(x,16) for x in """
30000000000000000000000000000000
a3000000000000000000000000000000
a00a000000000000000c000000000000
a05c00000000000000000000000c0000
a00c00000500000000000005c0000005
ac0c0050000a00000a00000500000a00
ac0ca000c000a00000a000050ac00000
ac0c300a00a00000a0a00050c0500a00
a00c3050a3a005c0aca3000c0c000000
ac05300a03c003c000c5a50505aa0300
a030305c0005050305a5aa05fcca3a00
a0050f3a00050aa03caac5cf5cca0ca0
a035f0500c50c3f05cf55c5300533cfc
""".split()]

def counts(i):
    return 2*(i//4)+min(i%4,2),2*(i//4)+max(i%4-2,0)

def size(i):
    u,v=counts(i)
    return u*v

def full(i):
    step=1<<((size(i)-size(i-1)).bit_length()-1)
    return (size(i)//step)*step

def mask(n):
    return (1<<n)-1

def walsh_pairs(n,row):
    # Walsh rows in bit-reversed order. Each sign is one of 01 and 10.
    assert 0<=row<n and (n&(n-1))==0
    bits,w=1,2
    for k in range(n.bit_length()-2,-1,-1):
        bits|=(bits^(mask(w) if row>>k&1 else 0))<<w
        w*=2
    return bits

def extend(i,blocks):
    p=full(i)
    L=sum(n for n,_ in blocks)
    assert L<=p<=size(i)<full(i+1)
    while L<p:
        h=min(L&-L,1<<((p-L).bit_length()-1))
        blocks.append((h,0))
        L+=h
        while len(blocks)>1 and blocks[-1][0]==blocks[-2][0]:
            a,x=blocks.pop()
            b,y=blocks.pop()
            blocks.append((a+b,2*max(x,y)))
    y=0
    off=0
    for j,(n,row) in enumerate(blocks):
        y|=walsh_pairs(n,row)<<(2*off)
        off+=n
        blocks[j]=(n,row+1)
    assert off==p and (size(i)-p)%2==0
    # New whole pairs 11. Future rows meet each in one position.
    y|=mask(size(i)-p)<<(2*p)
    return y


def sets_through(m):
    # Always keep the absolute seed coordinate numbers: never relabel by m.
    a=SEED[:m+1]
    blocks=[(64,32)]
    for i in range(16,m+1):
        a.append(extend(i,blocks))
    return a

def ones(x):
    # Increasing order of the set bits, including positions in the seed.
    for j,c in enumerate(x.to_bytes((x.bit_length()+7)//8,"little")):
        while c:
            t=c&-c
            yield 8*j+t.bit_length()-1
            c-=t

def corner(n,d=None):
    if n<1: raise ValueError("n must be positive")
    N=n*(n-1)//2
    if d is None: d=N
    if d<N: raise ValueError("Use d>=n(n-1)/2")
    if n==1: return [(0,0)]
    fullmask=mask(d)
    # First flag, omega_-, is at bit 0, the only position of a 2.
    rows=[(0,0),(fullmask^1,1)]
    if n==2: return rows
    # Second flag omega_+ at bit 1. A boolean sign is its flag's position.
    chain=[0,0]
    nextpos=2
    aset=sets_through(n-2)
    where={}
    used=0
    for i in range(1,n-1):
        pos=i%4 in (1,2)
        z=i%4 in (2,3)
        # Within this deadline: flag (if i=1, already added), chain, main.
        slot=1<<nextpos
        nextpos+=1
        support=chain[pos]|(slot if z else 1<<int(pos))
        chain[pos]|=slot
        for j in ones(aset[i]&~used):
            where[j]=nextpos
            nextpos+=1
        used|=aset[i]
        assert nextpos==i+2+used.bit_count() and nextpos<=(i+2)*(i+1)//2
        # Future folded entries vanish: padding with folded zeros is exact.
        buf=bytearray((nextpos+7)//8)
        for j in ones(aset[i]):
            loc=where[j]
            buf[loc//8]|=1<<(loc%8)
        w=support|int.from_bytes(buf,"little")
        assert w.bit_count()==size(i)+chain[pos].bit_count()
        rows.append((w if pos else w^fullmask,0))
    return rows

def strings(rows,d):
    for x,z in rows:
        a=format(x,"0%db"%d)[::-1][:d]
        b=format(z,"0%db"%d)[::-1][:d]
        yield "".join("2" if v=="1" else u for u,v in zip(a,b))

def crop(rows,n,d):
    maskd=mask(d)
    return [(x&maskd,z&maskd) for x,z in rows[:n]]

def check(rows,d):
    # Literal Hamming distances on ternary encodings; no sign/rank formula.
    if any((x&z) or (x|z).bit_length()>d or z!=int(i==1)
           for i,(x,z) in enumerate(rows)): return False
    seen=set()
    for (x,z),(u,v) in combinations(rows,2):
        t=((x^u)|(z^v)).bit_count()
        if not t or t>d or t in seen: return False
        seen.add(t)
    return True

def tests():
    a=sets_through(640-2)
    union=0; ideal=[]
    for i,x in enumerate(a[1:],1):
        union|=x
        if i<=15:
            ideal.append(union.bit_count())
            assert all((x>>(4*j)&15) in [0,3,5,10,12,15] for j in range(32))
        assert x.bit_count()==size(i)
        assert union.bit_count()<=(i+2)*(i+1)//2-i-2
        for y in a[1:i]:
            assert 2*(x&y).bit_count()==y.bit_count()
    assert ideal==[0,0,2,5,9,14,22,32,44,54,65,77,90,104,116]
    print("Bisections through m=638 and all prefix support budgets: PASS")
    nested=corner(640)
    # Every literal d through 465, including non-triangular dimensions.
    total=0
    for n in range(1,32):
        N=n*(n-1)//2
        for d in range(N,min(466,N+n)):
            r=crop(nested,n,d)
            assert corner(n,d)==r
            w=list(strings(r,d))
            assert all(len(s)==d and set(s)<=set("012") for s in w)
            assert sum(s.count("2") for s in w)==int(n>=2)
            dist=[sum(a!=b for a,b in zip(u,v)) for u,v in combinations(w,2)]
            assert set(dist)<=set(range(1,d+1)) and len(set(dist))==N
            if d==N: assert sorted(dist)==list(range(1,N+1))
            total+=1
    print("Literal maximum corners d=0..465, regenerated from scratch:",total,"PASS")
    cases=list(range(1,151))+[191,192,193,255,256,257,384,512,640]
    pairs=0
    for n in cases:
        N=n*(n-1)//2
        r=crop(nested,n,N)
        assert check(r,N)
        if n<=50: assert r==corner(n)
        pairs+=N
    print("Triangular corners of one 640-row array:",len(cases),"pairs:",pairs,"PASS")
    # Negative controls check distances as well as sentinel placement.
    bad=crop(nested,5,10)
    bad[1]=(mask(10),0)
    words=list(strings(bad,10))
    assert len({sum(a!=b for a,b in zip(u,v)) for u,v in combinations(words,2)})<10
    bad=crop(nested,18,153)
    bad[7]=bad[6]
    assert not check(bad,153)
    print("Reverting the sentinel at n=5 and duplicating a row at n=18: rejected")

if __name__=="__main__":
    if len(sys.argv)==1: tests()
    else:
        n=int(sys.argv[1])
        d=int(sys.argv[2]) if len(sys.argv)>2 else n*(n-1)//2
        print(*strings(corner(n,d),d),sep="\n")
