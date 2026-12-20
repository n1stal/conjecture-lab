import ctypes as C,time,sys
z=C.CDLL("libisl.so.23");p=C.c_void_p
def f(n,rt,*at):
 a=getattr(z,n);a.restype=rt;a.argtypes=list(at);return a
ctx=f('isl_ctx_alloc',p)()
read=f('isl_set_read_from_str',p,p,C.c_char_p); inter=f('isl_set_intersect',p,p,p); emp=f('isl_set_is_empty',C.c_int,p); co=f('isl_set_coalesce',p,p); nb=f('isl_set_n_basic_set',C.c_int,p); sub=f('isl_set_subtract',p,p,p)
sys.argv=['nine','+++-----+'];t0=time.time(); sig=sys.argv[1]; n=len(sig); v=['0']+['x'+str(i) for i in range(1,n+1)]; dims=','.join(v[1:]); signs='.'+sig
def A(x):
 r=read(ctx,('{ ['+dims+'] : '+x+' }').encode());assert r;return r
def log(k):
 print(k,nb(P),round(time.time()-t0,2),flush=True)
def add(x):
 global P;P=inter(P,A(x));assert P
def ors(l):return '('+' or '.join(l)+')'
def ands(l):return '('+' and '.join(l)+')'

def diff(r,left):
 return ands([r+'!='+g for g in left])
P=A(ands(['x1=1']+[v[t]+'<'+v[t+1] for t in range(1,n)]+[v[t+1]+'<'+v[t]+'+'+v[t-1] for t in range(4,n) if signs[t]=='-']+[v[t]+'-'+v[t-1]+'>=x2-1' for t in range(3,n+1)]))
if len(sys.argv)>2 and sys.argv[2] in ('low4','high4'):
 add('x4<=2x3' if sys.argv[2]=='low4' else 'x4>2x3')
elif len(sys.argv)>2:
 cv=list(map(int,sys.argv[2].split(',')))
 assert len(cv)==n
 add(ands([v[j]+'='+str(cv[j-1]) for j in range(1,n+1)]))
if signs[4]=='-':add('x3>=4')
if signs[4:6]=='-+':add(ands(['x2=2','x3>=4','x4=x3+1','x5=2x3']))
# add all short one-point conditions early; no assumption on unbounded ratios
for t in range(3,n+1):
 if signs[t-1]!='+':continue
 y=v[t-1]; x=v[t]; R='(2'+y+'-'+x+')'
 if signs[t]=='-':
  elem=ands(['2'+y+'>='+v[t+1],diff(R,v[:t])])
  if signs[t+1]=='+':
   add(x+'<2'+y);add(elem)
  else:add(ors([x+'>2'+y,elem]))
 else:add(ors([x+'>2'+y]+[R+'='+a for a in v[:t]]))
 P=co(P); assert P
def trim():
 global P
 P=co(P); assert P, 'ISL coalescing failed'
 flag=emp(P); assert flag in (0,1), 'ISL emptiness errored'
 if flag==1: print(sig,'EMPTY',round(time.time()-t0,2),flush=True);sys.exit()
def closure(u,N):
 # paid greedy at level u; in prefix N
 for i in range(u-1,1,-1):
  for j in range(i,0,-1):
   s=v[i]+'+'+v[j]; add(ors([s+'<'+v[u]]+([s+'>='+v[u+1]] if u<N else [])+[s+'='+v[u]+'+'+v[k] for k in range(j)]))
  trim()
def bad(t):
 opts=[]
 for i in range(2,t):
  for j in range(2,i+1):
   s=v[i]+'+'+v[j];opts+=[ands([s+'>='+v[t+1]]+[s+'!='+v[t]+'+'+v[k] for k in range(j)])]
 add(ors(opts));trim()
# Earliest known short canonical prefixes first; at the last one, interleave current pair constraints and upper-prefix witnesses.
covered=2
for N in range(3,n+1):
 if signs[N]!='+':continue
 for Q in range(N,covered,-1):
  closure(Q,N)
  if Q>=6 and signs[Q-2:Q]=='--':bad(Q-1)
 covered=N
trim()
# Non-vacuity: the necessary region is not empty.
assert emp(P)==0
shape=ands([ors(['x3=2x2','x3=2x2-1']),'x4>=3x2-1','x5=x3+x4-x2',
 'x6=2x4-x2','x7=x3+2x4-2x2','x8=x3+3x4-3x2','x9=x3+4x4-4x2'])
P=sub(P,A(shape)); assert P and emp(P)==1
print('PASS: difference of independent integral polyhedra is empty')

