"""Compare raw export DAG expression hashes, ignoring only alpha binder names."""
import hashlib,json,sys
ROOT='UniquePathLabel.'
TARGETS={ROOT+'not_popcount_upper',ROOT+'cyclic_unbounded_gap',ROOT+'cyclic_linear_gap'}
def H(*args):
 return hashlib.sha256(json.dumps(args,separators=(',',':'),sort_keys=True).encode()).hexdigest()
def parse(path):
 N={0:''};L={0:H('zero')};E={}; D={}
 for line in open(path):
  d=json.loads(line)
  if 'in' in d:
   idx=d['in'];data=(d['str'] if 'str' in d else d['num']);child=(data['str'] if 'str' in data else str(data['i']))
   N[idx]=(N[data['pre']]+'.'+child if data['pre'] else child)
  elif 'il' in d:
   i=d.pop('il');k,a=next(iter(d.items()))
   if k=='param':x=N[a]
   elif k=='succ':x=L[a]
   elif k in ('max','imax'):x=[L[j] for j in a]
   else:raise Exception(d)
   L[i]=H(k,x)
  elif 'ie' in d:
   i=d.pop('ie');k,a=next(iter(d.items()))
   if k=='sort':x=L[a]
   elif k=='const':x=(N[a['name']],tuple(L[j] for j in a['us']))
   elif k in ('lam','forallE'):x=(a['binderInfo'],E[a['type']],E[a['body']])
   elif k=='app':x=(E[a['fn']],E[a['arg']])
   elif k=='proj':x=(N[a['typeName']],a['idx'],E[a['struct']])
   elif k=='letE':x=(a['nondep'],E[a['type']],E[a['value']],E[a['body']])
   elif k in ('bvar','natVal','strVal'):x=a
   else:raise Exception(d)
   E[i]=H(k,x)
  elif any(k in d for k in ('def','thm','axiom','opaque')):
   k,a=next(iter(d.items()));n=N[a['name']]
   if n.startswith(ROOT):
    D[n]=(k,tuple(N[j] for j in a['levelParams']), E[a['type']], E[a['value']] if k=='def' else None)
 return D
A=parse('Challenge.ndjson');B=parse('Solution.ndjson')
count=0
for name,d in sorted(A.items()):
 if d[0]=='def' or name in TARGETS:
  assert name in B,(name,'missing solution declaration')
  assert d==B[name],(name,d,B[name])
  print('PASS',name,'type',d[2], 'body',d[3] or '(theorem proofs intentionally differ)')
  count+=1
assert TARGETS<=A.keys()
print(f'PASS raw model and selected type: {count} declarations; binder names alpha ignored; pinned Mathlib constant references exact.')
