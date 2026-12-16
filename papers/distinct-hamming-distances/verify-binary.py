#!/usr/bin/env python3
"""Check the exact binary Hamming witnesses using Python 3.10+ and no packages.

python3 verify-binary.py             # validate every length and distance
python3 verify-binary.py --literal   # also compare each pair character by character
python3 verify-binary.py 81          # print the literal 81 words, length 3240
"""
import gzip
from hashlib import sha256
from pathlib import Path
import sys

DATA = Path(__file__).with_name("binary.hex.gz")

def parity_limit(n):
    # Minimize the dimension allowed by separately counting even and odd slots.
    N = n*(n-1)//2
    return min(max(2*a*(n-a)-1,2*(N-a*(n-a))) for a in range(n+1))

def all_sets():
    with gzip.open(DATA, "rt", encoding="ascii") as file:
        for n in range(2,124):
            q = parity_limit(n)
            if file.readline() != f"{n} {q}\n":
                raise ValueError(f"missing/wrong dimension at {n}")
            words = []
            for _ in range(n):
                h = file.readline().strip()
                if len(h) != (q+3)//4 or set(h)-set("0123456789abcdef"):
                    raise ValueError("malformed hex")
                w = int(h,16)
                if w.bit_length()>q:
                    raise ValueError("word outside cube")
                words.append(w)
            yield n, q, words
        if file.read():
            raise ValueError("unexpected extra data")

def verify(n,q,words,literal=False):
    ds = sorted((a^b).bit_count() for i,a in enumerate(words) for b in words[:i])
    N = n*(n-1)//2
    if n!=len(words) or len(set(ds))!=N or not ds[0] or ds[-1]!=q:
        raise ValueError("invalid pair distances")
    if q==N and ds!=list(range(1,q+1)):
        raise ArithmeticError("incomplete interval")
    if literal:
        ss = [format(w,"0%db"%q) for w in words]
        direct = [sum(x!=y for x,y in zip(s,t)) for i,s in enumerate(ss) for t in ss[:i]]
        if sorted(direct)!=ds:
            raise ArithmeticError("direct comparison and XOR disagree")
    return ds

def main(args):
    literal = args==["--literal"]
    order = int(args[0]) if args and not literal else 0
    if order and not 2<=order<=123: raise ValueError("use orders 2..123")
    total,full,flips = 0,[],0
    for n,q,words in all_sets():
        if order and order!=n: continue
        ds = verify(n,q,words,literal)
        if order:
            for w in words: print(format(w,"0%db"%q))
            return
        total += len(ds)
        if len(ds)==q: full.append(n)
        # For the anchored constructions, changing the first word loses the diameter
        # unless it creates a second diameter; require an actual rejection.
        changed = words[:]
        changed[0] ^= 1
        try: verify(n,q,changed)
        except ValueError: flips += 1
        else: raise ArithmeticError(f"unexpected accepted mutation at n={n}")
    print(f"PASS: 122 orders (2..123), {total} distinct-pair checks, literal={literal}")
    print(f"PASS: full intervals at {len(full)} orders: {full}")
    print(f"PASS: rejected {flips} one-bit mutations")
    print(f"data sha256: {sha256(DATA.read_bytes()).hexdigest()}")

if __name__=="__main__":
    main(sys.argv[1:])

