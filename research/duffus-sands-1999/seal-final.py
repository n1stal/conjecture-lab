#!/usr/bin/env python3
"""Create an immutable proof-only release after complete strict identical fresh replay."""
import hashlib,json,pathlib,re,tarfile,datetime
W=pathlib.Path(__file__).resolve().parent
L=W/'lean'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
modules=['Mathlib.Order.Irreducible','Mathlib.Order.Birkhoff','DuffusSandsPoset','DuffusSandsCharges','DuffusSandsLattice','DuffusSandsSharpScalar','DuffusSandsLift','DuffusSandsChain','DuffusSandsScore','DuffusSandsSmallChains','DuffusSandsUniqueMin','DuffusSandsOptimal','DuffusSandsLatticeReverse','DuffusSandsSharpLattice']
records={}; include=[]
for m in modules:
    rel=pathlib.Path(m.replace('.','/')+'.olean')
    src=rel.with_suffix('.lean')
    if not m.startswith('Mathlib.'):
        srcsha=sha(L/src);include.append(L/src)
        escape=re.compile(r'^\s*(?:axiom|sorry|admit)\b|\b(?:sorry|admit|native_decide|sorryAx)\b',re.M)
        # Reject proof escapes, excluding comments; current project source contains none.
        txt=(L/src).read_text()
        assert not escape.search(txt),f'escape token in {src}'
    else:
        srcsha=(L/'logs'/(m+'.good-sha')).read_text().strip()
    staged=L/'objects'/rel; fresh=W/'fresh/objects'/rel
    sobj=sha(staged);fobj=sha(fresh)
    assert sobj==fobj,(m,sobj,fobj)
    rec={'source_sha256':srcsha,'object_sha256':sobj,'logs':{}}
    for phase, folder in [('staged',L/'logs'),('fresh',W/'fresh/logs')]:
        good=folder/(m+'.good-sha'); log=folder/(m+'.log')
        assert good.read_text().strip()==srcsha,(m,phase,'source mismatch')
        text=log.read_text()
        assert f'SOURCE SHA256 {srcsha}\n' in text
        assert 'END code=0' in text and 'guard=OK' in text
        ax=re.findall(r'depends on axioms: \[([^\]]*)\]',text)
        if not m.startswith('Mathlib.'):
            assert ax and all(set(x.strip() for x in a.split(','))<={'propext','Classical.choice','Quot.sound'} for a in ax)
        rec['logs'][phase]={'sha256':sha(log),'axioms':ax}
        include.extend([good,log])
    records[m]=rec
manifest={'status':'Strict staged and fresh isolated replay, byte-identical all 14 generated objects; only standard axioms.','lean':'v4.36.0','mathlib_commit':'fc4f59e577feb1a4956671bc04ac18aaaf8cd842','module_order':modules,'modules':records}
extras=[L/'check-one.py',W/'seal-final.py',W/'README.md',W/'PROOF.md',W/'OPTIMAL-BASE.md',W/'paper.tex',W/'paper.pdf',W/'paper-tectonic-build.log']
for name in ['INDEPENDENT-FINAL-AUDIT.md','SOURCE-PRIORITY-NOTE.md','fresh/replay.log']:
    p=W/name
    if p.is_file():extras.append(p)
include.extend(extras)
manifest['files']={str(p.relative_to(W)):sha(p) for p in include}
M=W/'FINAL-VERIFIED-MANIFEST.json';M.write_text(json.dumps(manifest,indent=2)+'\n');include.append(M)
out=W.parent/'duffus-sands-1999-FULL-STRICT-FRESH-20261204.tar.gz'
assert not out.exists(),out
with tarfile.open(out,'w:gz') as z:
    for p in sorted(include):z.add(p,arcname=str(pathlib.Path(W.name)/p.relative_to(W)))
print(out,sha(out),out.stat().st_size,sha(M),len(modules),len(include))
