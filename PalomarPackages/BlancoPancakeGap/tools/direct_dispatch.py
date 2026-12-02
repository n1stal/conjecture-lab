import re,itertools
s=open('FiniteDispatch.lean').read()
a=s.index('  have hCases :')
b=s.index('\ntheorem five_small_abs_from_bundle',a)
part=s[a:b]
# extract leaf bodies of the known-generated proof
pats=list(itertools.chain.from_iterable(itertools.combinations_with_replacement(range(1,5),q) for q in range(2,5)))
leafs={}
for p,match in zip(pats,re.finditer(r'  · obtain ⟨rfl,rfl,rfl,rfl⟩:=h\d+\n',part)):
  start=match.end(); end=re.search(r'^  · obtain ⟨rfl,rfl,rfl,rfl⟩:=h\d+\n',part[start:],re.M)
  body=part[start:start+end.start()] if end else part[start:]
  leafs[tuple(p.count(i) for i in range(1,5))]=[l[4:] if l.startswith('    ') else l for l in body.strip('\n').splitlines()]
assert len(leafs)==65,len(leafs)
names=['A','B','C','D']
def go(pre,indent):
  i=len(pre)
  if i==4:return [' '*indent+l for l in leafs[tuple(pre)]]
  high=4-sum(pre);low=max(0,2-sum(pre)) if i==3 else 0
  name=names[i]
  lines=[' '*indent+f'have h{ name}hi:{name}≤{high}:=by omega']
  if low>0:lines+=[' '*indent+f'have h{name}lo:{low}≤{name}:=by omega']
  lines+=[' '*indent+f'interval_cases {name}']
  for x in range(low,high+1):
    child=go(pre+[x],indent+2)
    # put leading bullet on child's first tactic
    child[0]=' '*indent+'· '+child[0][indent+2:]
    lines+=child
  return lines
direct=s[:a]+'\n'.join(go([],2))+'\n'+s[b:]
open('FiniteDispatchDirect.lean','w').write(direct)
