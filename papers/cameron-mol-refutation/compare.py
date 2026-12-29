"""Cross-check all fields from two separately computed certificates."""
import re
import sys
from pathlib import Path
assert len(sys.argv)==4, 'expected Python, C++21, C++22 outputs'
def rows(raw):
    out={}
    for line in raw.splitlines():
        if line.startswith("n"):
            n,N,S=map(int,re.match(r'n[= ](\d+).*? N[= ](\d+) S[= ](\d+)$',line).groups())
            assert (n,0) not in out
            out[n,0]=(N,S)
        elif re.fullmatch(r'\d+ \d+ \d+ -?\d+',line):
            d,C,T,D=map(int,line.split())
            assert (n,d) not in out
            out[n,d]=(C,T,D)
            assert N*T-S*C==D
    return out
a=rows(Path(sys.argv[1]).read_text())
b=rows('\n'.join(Path(x).read_text() for x in sys.argv[2:]))
assert set(a)=={(n,d) for n in (21,22) for d in range(n//2+1)}
assert a==b
print("PASS: base moments in both graphs and all 21 distinct edge-toggle cases agree exactly.")
