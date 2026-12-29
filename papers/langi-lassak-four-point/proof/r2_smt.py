from ctypes import *
import itertools,time,hashlib
from math import gcd
P=[(-8,0),(0,-1),(8,0),(5,4),(0,8),(-5,4)]
D={(x-u,y-v) for x,y in P for u,v in P}
def edges(S):
 out=set()
 for (x,y),(u,v) in itertools.permutations(S,2):
  a,b=v-y,x-u; g=gcd(a,b);a//=g;b//=g;h=a*x+b*y
  if all(a*i+b*j<=h for i,j in S): out.add((a,b,h))
 return sorted(out)
H=edges(P);G=edges(D);assert len(H)==6 and len(G)==12
z=CDLL('libz3.so.4')
def bind(name,R,*A):
 f=getattr(z,name); f.restype=R;f.argtypes=A;return f
mkcfg=bind('Z3_mk_config',c_void_p);mkctx=bind('Z3_mk_context',c_void_p,c_void_p);ev=bind('Z3_eval_smtlib2_string',c_char_p,c_void_p,c_char_p);dctx=bind('Z3_del_context',None,c_void_p);dcfg=bind('Z3_del_config',None,c_void_p)
def solve(op,den,num,omit=-1):
 l=['(set-option :timeout 175000)','(set-logic QF_LRA)']
 for i in range(4):
  for k in ['x','y']:l.append(f'(declare-const {k}{i} Real)')
  for a,b,h in H:l.append(f'(assert (<= (+ (* {a} x{i}) (* {b} y{i})) {h}))')
 # Nothing further: all four points independently labelled, no order even on x.
 for idx,(i,j) in enumerate(itertools.combinations(range(4),2)):
  if idx==omit:continue
  # difference body rather than its half; extra factor 2 here
  terms=[f'({op} (+ (* {2*den*a} (- x{i} x{j})) (* {2*den*b} (- y{i} y{j}))) {num*h})' for a,b,h in G]
  l.append('(assert (or '+' '.join(terms)+'))')
 l+=['(check-sat)']; payload='\n'.join(l).encode();c=mkcfg();ctx=mkctx(c);t=time.time();s=ev(ctx,payload).decode().strip()
 print(op,num,den,'omit',omit,s,'seconds',round(time.time()-t,3),'smt_sha256',hashlib.sha256(payload).hexdigest(),flush=True)
 dctx(ctx);dcfg(c);return s
print('facets C and C-C:',H,G,flush=True)
assert solve('>=',13,16)=='sat'
assert solve('>',13,16,0)=='sat'
assert solve('>',13,16)=='unsat'
