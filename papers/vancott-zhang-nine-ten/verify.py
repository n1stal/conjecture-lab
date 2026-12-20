"""R2 independent checker (integer gaps, explicit possible greedy intervals).
Requires libz3 and Python 3; no file IO except the JSON witness list in __main__.
"""
from itertools import product,combinations_with_replacement
from ctypes import CDLL,c_void_p,c_char_p
import json,time,sys
z=CDLL('libz3.so.4')
def bind(name,ret,*args):
 f=getattr(z,name); f.argtypes=args;f.restype=ret;return f
cfg=bind('Z3_mk_config',c_void_p)()
mk=bind('Z3_mk_context',c_void_p,c_void_p)
run=bind('Z3_eval_smtlib2_string',c_char_p,c_void_p,c_char_p)
end=bind('Z3_del_context',None,c_void_p)
def op(symbol,*args):
 if len(args)==1 and symbol in ('and','or'):return args[0]
 if not args and symbol=='or':return 'false'
 return '('+' '.join((symbol,)+args)+')'
def necessary(word, fixed=(), outside=None, timeout=90000):
 n=len(word)
 assert n>=4 and word.startswith('+++') and word.endswith('+')
 # c[0] is the remainder 0; a denomination is 1 + a sum of strictly positive integer gaps.
 c=['0','1']+['c'+str(i) for i in range(2,n+1)]
 lines=['(set-option :timeout '+str(timeout)+')','(set-logic QF_LIA)']
 def require(x):lines.append(op('assert',x))
 for i in range(2,n+1):
  d='d'+str(i)
  lines.append('(declare-const '+d+' Int)')
  require(op('>=',d,'1'))
  lines.append('(define-fun '+c[i]+' () Int '+op('+',c[i-1],d)+')')
 if fixed:
  assert len(fixed)==n
  for i,t in enumerate(fixed,1):require(op('=',c[i],str(t)))
 sign='0'+word
 if sign[4]=='-':require(op('>=',c[3],'4'))
 p=lambda i,j:op('+',c[i],c[j])
 for j in range(3,n+1):
  if sign[j]=='+':
   # In C_j, for every two-coin target s using coins <=c_i,
   # if greedy takes a later c[k], its leftover must be a coin (or 0).
   for i in range(1,j):
    for h in range(1,i+1):
     s=p(h,i)
     for k in range(i+1,j+1):
      forbidden=[op('<',s,c[k])]
      if k<j:forbidden.append(op('>=',s,c[k+1]))
      # s-c[k] < c[h] whenever c[k] is the largest affordable coin here.
      # Expand all equalities explicitly, no floor functions or symbolic arrays.
      require(op('or',*(forbidden+[op('=',s,p(k,r)) for r in range(h)])))
  else:
   # Smallest counterexample protected by full orderliness and below KZ upper bound.
   require(op('<',c[j+1],p(j,j-1)))
   if sign[j-1]=='-':
    # Cai pair is bad AND cannot occur earlier than next coin.
    ways=[]
    for i in range(2,j):
     for h in range(2,i+1):
      s=p(h,i); ways.append(op('and',op('>=',s,c[j+1]),*(op('distinct',s,p(j,r)) for r in range(h))))
    require(op('or',*ways))
   else:
    # Parent canonical: branch m=2. All higher ratios are deliberately unconstrained.
    s=p(j-1,j-1)
    require(op('or',op('>',c[j],s),op('and',op('>=',s,c[j+1]),*(op('distinct',s,p(j,r)) for r in range(j-1)))))
 if outside is not None:
  assert word=='+++-----+' and outside in ('shape','smaller')
  a=c[2]; k=c[3]; d=op('-',c[4],a)
  # Exclude the two linear forms with steps D,D,D following the initial stage.
  shape=op('and',op('or',op('=',k,p(2,2)),op('=',op('+',k,'1'),p(2,2))),op('>=',d,op('-',p(2,2),'1')),op('=',c[5],op('+',k,d)),op('=',c[6],op('+',a,op('*','2',d))),op('=',c[7],op('+',k,op('*','2',d))),op('=',c[8],op('+',k,op('*','3',d))),op('=',c[9],op('+',k,op('*','4',d))))
  if outside=='smaller': shape=op('and',shape,op('=',d,op('-',p(2,2),'1')))
  require(op('not',shape))
 ctx=mk(cfg)
 try:
  script='\n'.join(lines+['(check-sat)']);ans=run(ctx,script.encode()).decode().strip()
  assert ans in ('sat','unsat','unknown'),repr(ans)
  return ans
 finally:end(ctx)
# Independent polynomial-based coin count.
def direct(c):
 if len(c)<=2:return '+',None
 U=c[-1]+c[-2]; mask=(1<<(U+1))-1
 covered=1; layers=[1]
 while covered != mask:
  covering=covered
  for d in c:covering|=covered<<d
  covered=covering & mask
  assert covered!=layers[-1]
  layers.append(covered)
 for a in range(1,U):
  q=a;k=0
  for d in reversed(c):
   m,q=divmod(q,d);k+=m
  # all amounts payable in <=k-1 coins (k>=1)
  if (layers[min(k-1,len(layers)-1)]>>a)&1:return '-',a
 return '+',None
def states(c):
 assert c[0]==1 and all(i<j for i,j in zip(c,c[1:]))
 return ''.join(direct(c[:i])[0] for i in range(1,len(c)+1))
def verify(W):
 # Fail closed on all verdicts, including solver UNKNOWN.
 universe={'+++'+''.join(a)+'+' for a in product('+-',repeat=6)}
 masks=['--+-+?','-?-+??','-?-??-','-??-+-','?-+-+-']
 maskneg={w for w in universe if any(all(m=='?' or m==v for m,v in zip(mask,w[3:9])) for mask in masks)}
 assert len(W)==48 and maskneg==universe-set(W)
 for w in sorted(universe):
  if w in W:
   v=W[w];assert states(v)==w and v[1]==2 and necessary(w,fixed=v)=='sat'
  else:assert necessary(w)=='unsat',w
 print('48 proper positive controls; 16 unbounded exclusions')
 assert necessary('+++-----+',outside='shape')=='unsat'
 # Trying to delete all m>2 systems must fail. Provide witnesses from both branches.
 for a,m,k in [(3,2,5),(2,2,4),(17,4,33),(17,4,34),(5,5,10),(5,4,9)]:
  D=(m-1)*(2*a-1); v=[1,a,k,a+D,k+D,a+2*D,k+2*D,k+3*D,k+4*D]
  assert states(v)=='+++-----+' and necessary('+++-----+',fixed=v)=='sat'
  assert necessary('+++-----+',fixed=v,outside='shape')=='unsat'
  if m>2:assert necessary('+++-----+',fixed=v,outside='smaller')=='sat'
 # One deliberately mutated eleven-coin witness; first failed full amount 29.
 good=[1,2,4,5,7,9,12,14,17,22,27];bad=good[:-1]+[26]
 assert states(good)=='+++-------+' and necessary('+++-------+',fixed=good)=='sat'
 assert direct(bad)==('-',29) and necessary('+++-------+',fixed=bad)=='unsat'
 # Last-plus construction, with each actual resultant prefix word checked.
 totals=[]
 for n in range(2,11):
  count=0
  for s in product('+-',repeat=n-2):
   w='++'+''.join(s); t=w.rindex('+')+1; head=w[:t]
   if t==2:v=[1,3]
   elif '-' not in head:v=[2**i for i in range(t)]
   elif head.ljust(10,'+') in W:v=W[head.ljust(10,'+')][:t]
   else:continue
   if t<n:
    u=v[-1]; h=next(x for x in range(1,u) if x not in v)
    v=v+[2*u-h]+list(range(2*u+1,2*u+n-t))
   assert states(v)==w;count+=1
  totals.append(count)
 assert totals==[1,2,3,5,9,15,28,55,103],totals
 print('nine-shape complement EMPTY; both E/F with m>2 survive; 27->26 fails at 29')
 print('all word counts (n=2..10):',totals)
if __name__=='__main__':
 assert __debug__, 'run without -O'
 with open(sys.argv[1]) as f:verify(json.load(f))
