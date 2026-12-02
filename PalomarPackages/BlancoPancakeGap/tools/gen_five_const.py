import generate_reduced as G
from generate_reduced import *
G.OUT=Path("five");G.OUT.mkdir(exist_ok=True)
special=[]
for c in itertools.combinations_with_replacement(range(1,5),5):
    ind,w=word_operator(5,c)
    if 5*S-max(w.sum(axis=0)) >= 93000000: continue
    data=vec(5,c,F(93,100));assert data is not None
    special.append(G.export(5,c,F(93,100),data))
# rfl glue after rw
for f in G.OUT.glob("*.lean"):
    s=f.read_text()
    import re
    s=re.sub(r'(^  rw \[check[^\n]+\]$)',r'\1\n  rfl',s,flags=re.M)
    f.write_text(s)
(G.OUT/"special.json").write_text(json.dumps(special))
print(special)
