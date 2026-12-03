from pathlib import Path
import hashlib, json, re
import yaml
from jsonschema import Draft7Validator
root=Path(__file__).resolve().parent
raw=(root/'F12PalomarDefinitions.lean').read_bytes()
ch=(root/'Challenge.lean').read_bytes()
assert ch.startswith(raw)
assert ch[len(raw):].decode().count('theorem palomar_main_result') == 1
assert len(re.findall(rb'(?m)^\s*sorry\s*$',ch)) == 1
r=raw.decode()
assert not re.search(r'(?m)^\s*(theorem|lemma|structure|inductive|axiom|opaque)\b',r)
assert not re.search(r'\b(?:by|sorry|admit)\b',re.sub(r'(?m)^--.*$','',r))
assert all(m.startswith('Mathlib.') for m in re.findall(r'(?m)^public import (\S+)',r))
assert ch.count(b'\n') <=1000 and len(ch)<=100*1024
for p in root.glob('*.lean'):
    assert p.read_text().splitlines()[0]=='module',p.name
    assert len(p.read_text().splitlines())<=10000,p.name
    if p.name!='Challenge.lean':
        assert not re.search(r'(?m)^\s*(sorry|admit|axiom)\b',p.read_text()),p.name
for line in (root/'source-SHA256SUMS').read_text().splitlines():
    sha,name=line.split()
    p=root/name
    assert hashlib.sha256(p.read_bytes()).hexdigest()==sha,name
assert hashlib.sha256((root/'F12Solution.lean').read_bytes()).hexdigest()=='a4d03500d7a6ff3446c96fe7522205ceb05b00ad78c57396fa14a94c426e4577'
assert hashlib.sha256((root/'F12CompositeEmbedding.lean').read_bytes()).hexdigest()=='3a4e82d999f0ea6003d2350405535ce493624314307498612d207713eb331399'
cmp=json.loads((root/'comparator.json').read_text())
assert cmp['theorem_names']==['HybridGPT.palomar_main_result']
assert cmp['definition_names']==[] and cmp['enable_nanoda']
assert set(cmp['permitted_axioms'])=={'propext','Quot.sound','Classical.choice'}
meta=yaml.safe_load((root/'formalization.yaml').read_text())
schema=json.loads((root/'formalization-schema-v04-audit.json').read_text())
Draft7Validator(schema).validate(meta)
assert not any(s.get('type')=='original-proof' for s in meta['sources'])
assert len([s for s in meta['sources'] if s['relationship']=='formalizes'])==1
assert meta['sources'][0]['relationship']=='formalizes'
assert any('Wang' in s.get('title','') or 'Ximing Wang' in s.get('authors',[]) for s in meta['sources'])
assert any(x['relationship']=='builds-on' and 'vexpaer/justsomepaper' in x['id'] for x in meta['related_formalizations'])
assert '86a38964c63223a72192efe371267fab8d0bea46' in meta['sources'][0]['location']
lock=json.loads((root/'lake-manifest.json').read_text())
assert any(p.get('name')=='mathlib' and p.get('rev')=='fc4f59e577feb1a4956671bc04ac18aaaf8cd842' for p in lock['packages'])
log=(root/'strict-replay.log').read_text()
assert log.count('\nPASS ')==13 and 'FRESH_FULL_CLOSURE_13_OF_13_EXIT=0' in log
assert 'sorryAx' not in log
print('PASS: byte-identical proof-free Challenge prefix, one theorem placeholder, no local imports or proof-bearing statement records, 13 canonical source hashes, exact single target, module sizes and pinned metadata v0.4 schema.')
print('PASS: source-based F12 origin, prior Wang square lemma and reducible-case credit, exact Nov30 source pin.')
print('Canonical source already strict; wrapper is source-only, not yet mechanically verified.')
