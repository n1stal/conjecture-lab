from pathlib import Path
import json,re,hashlib
p=Path(__file__).resolve().parent
old=p.parent/'one-pr-all-partial-palomar-port-DRAFT'
defs=(p/'PRPalomarDefinitions.lean').read_text()
challenge=(p/'Challenge.lean').read_text()
solution=(p/'Solution.lean').read_text()
assert challenge.startswith(defs+'\n')
assert all(x.startswith('public import Mathlib.') for x in defs.splitlines() if x.startswith('public import '))
assert not re.search(r'^\s*(?:theorem|lemma|axiom|structure|inductive)\b',defs,re.M)
# Discard block/line comments: no extracted or embedded proof terms in any definition.
clean=re.sub(r'/\-.*?\-/', '',defs,flags=re.S)
assert not re.search(r'\b(?:sorry|admit|by|axiom)\b',clean)
names=re.findall(r'^\s*(?:def|abbrev)\s+(\w+)',clean,re.M)
expected=['RawWire','rawOutput','rawCount','OnePR','hLat','uLat','Q','height','radius',
'Vec2','stereographic','rotate','azimuth','Vec3','pole3','signR','pauliProj','ket',
'Born','rowDir','AInput','BInput','aDir','bDir','target']
assert names==expected,(names,expected)
def header(s):
    return re.search(r'theorem palomar_main_result[^:]*(?::.*?)(?=:=)',s,re.S).group(0)
assert header(challenge)==header(solution)
assert challenge.count(':= by sorry')==1
assert not re.search(r'\b(?:sorry|admit|axiom)\b',re.sub(r'/\-.*?\-/', '',solution,flags=re.S))
config=json.loads((p/'comparator.json').read_text())
assert config['theorem_names']==['AllPartialPR.palomar_main_result']
assert config['definition_names']==[] and config['enable_nanoda']
assert set(config['permitted_axioms'])=={'propext','Quot.sound','Classical.choice'}
orig=['PRWire','PRWinding','PRGrid','PRRawWire','PRLatitude','PRAzimuth','PRGeometry',
      'PRQuantum','PRBorn','PRScenario','PRSolution']
for f in orig:
    q=Path(f+'.lean')
    assert (p/q).read_bytes()==(old/q).read_bytes(),f
for f in ['PROOF.md','paper.tex','paper.pdf','canonical-fresh-replay.log','lean-toolchain','lake-manifest.json']:
    assert (p/f).read_bytes()==(old/f).read_bytes(),f
for f in p.glob('*.lean'):
    assert f.read_text().splitlines()[0]=='module' and len(f.read_text().splitlines())<=10000,f
assert len(challenge.splitlines())<=1000 and len(challenge.encode())<=100*1024
assert '"PRPalomarDefinitions"' in (p/'lakefile.toml').read_text()
print("Statement source alignment audit: PASS (source-only; no Lean invocation)")
print("Literal definition closure:",len(names),"proof-free definitions, identical prefix",len(defs.encode()),"bytes")
print("Canonical proof modules preserved:",len(orig))
print("Main theorem target:",config['theorem_names'][0])
for f in ['Challenge.lean','PRPalomarDefinitions.lean','Solution.lean','comparator.json']:
    print(hashlib.sha256((p/f).read_bytes()).hexdigest(),f)
