#!/usr/bin/env python3
"""Read-only exact static audit. Does not claim Lean replay."""
import hashlib,json,pathlib,re
P=pathlib.Path(__file__).resolve().parent
sha=lambda b:hashlib.sha256(b).hexdigest()
mods={}
for l in (P/'ORIGINAL-LEAN-SHA256.txt').read_text().splitlines():
    h,f=l.split(); mods[f[:-5]]=h
assert len(mods)==28
order=[x.split('/')[-1] for x in (P/'modules.txt').read_text().splitlines() if x.startswith('CausalProof/')]
assert set(order)==set(mods) and len(order)==len(mods)
for i,m in enumerate(order):
    f=P/'CausalProof'/f'{m}.lean';s=f.read_text()
    assert s.startswith('module\n')
    assert sha(s.replace('public import CausalProof.','public import ').encode())==mods[m]
    for dep in re.findall(r'(?m)^public import CausalProof\.(\w+)',s):
        assert dep in order[:i],(m,dep)
    s=re.sub(r'(?s)/-.*?-/', '', s)
    s=re.sub(r'(?m)--.*$', '', s)
    assert not re.search(r'\b(sorry|admit|native_decide|axiom)\b',s),m
C=(P/'Challenge.lean').read_text();S=(P/'Solution.lean').read_text()
assert all(x.startswith('Mathlib.') for x in re.findall(r'(?m)^public import (\S+)',C))
assert C.count(':= by sorry')==5
assert not re.search(r'\b(sorry|admit|native_decide|axiom)\b',S)
for t in (P/'RAW-STATEMENTS.txt').read_text().strip().split('\n\n/-- '):
    if not t.startswith('/-- '):t='/-- '+t
    t=t.strip()
    assert t in C and t in S,t[:100]
assert len(json.loads((P/'comparator.json').read_text())['theorem_names'])==5
for f in P.rglob('*'):
    if f.is_file():assert f.suffix not in ['.olean','.ir','.sig'],f
print('STATIC PASS: 28 exact import-prefix source transformations, all local dependencies ordered; five identical raw signatures; Challenge Mathlib-only; no solution holes or proof escapes; no compiled objects.')
