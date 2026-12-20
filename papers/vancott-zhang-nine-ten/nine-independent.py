"""Independent exact nine-coin progression check (Python stdlib, integer arithmetic)."""
from functools import reduce
from itertools import combinations_with_replacement
from math import gcd
from collections import Counter
import time,sys
def vc(z,m):return tuple([z]+[0]*(m-1))
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def mul(s,x):return tuple(s*a for a in x)
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def primitive(x):
 d=reduce(gcd,x,0);return tuple(a//d for a in x) if d>1 else tuple(x)
def make(heights,mut=False):
 h=len(heights);m=h+1;t=vc(1,m);zero=vc(0,m)
 basis=[tuple(int(i==j) for j in range(m)) for i in range(m)]
 r=[t]
 for i in range(1,h):r.append(add(add(r[-1],t),basis[i]))
 D=add(r[-1],basis[h])
 vals=[(i,j,add(r[i],mul(j,D))) for j in range(max(heights)) for i in range(h) if heights[i]>j]
 if vals[-1][0]!=vals[-2][0]:return
 c=[zero]+[a[2] for a in vals]
 counts=Counter()
 # S-expression atoms encoded as linear forms tagged 'a'; inequality form >=0.
 def ge(x,y):return ('a',sub(x,y))
 def gt(x,y):return ge(x,add(t,y))
 def eq(x,y):return ('&',ge(x,y),ge(y,x))
 def ne(x,y):return ('|',gt(x,y),gt(y,x))
 def OR(*x):return ('|',*x)
 def AND(*x):return ('&',*x)
 def pay(s,j):
  return OR(*[AND(ge(s,c[i]),*([] if i==j else [gt(c[i+1],s)]),OR(*[eq(s,add(c[i],c[v])) for v in range(i+1)])) for i in range(1,j+1)])
 def neg(f):
  if f[0]=='a':return ('a',sub(mul(-1,f[1]),t))
  return ('&' if f[0]=='|' else '|',*[neg(z) for z in f[1:]])
 fail=[gt(c[3],mul(3,t))]+[gt(add(c[j],c[j-1]),c[j+1]) for j in range(4,9)]
 s=mul(2,c[3]);fail+=[OR(gt(c[4],s),AND(ge(s,c[5]),neg(pay(s,4))))]
 for j in range(5,9):
  fail.append(OR(*[AND(ge(add(c[x],c[y]),c[j+1]),*[ne(add(c[x],c[y]),add(c[j],c[i])) for i in range(x)]) for x,y in combinations_with_replacement(range(2,j),2)]))
 # since s>=c[j+1]>c[j] and s<=2c[j-1]<2c[j], residual s-c[j]<c[x].
 for x,y in combinations_with_replacement(range(1,9),2):
  s=add(c[x],c[y])
  for i in range(y+1,10):
   fail.append(OR(gt(c[i],s),*([ge(s,c[i+1])] if i<9 else []),*[eq(s,add(c[i],c[k])) for k in range(x)]))
 # negate conclusion
 a,k,b=c[2:5];d=sub(b,a)
 fail.append(OR(AND(ne(k,mul(2,a)),ne(k,sub(mul(2,a),t))),gt(sub(mul(2,a),t),d),*[ne(c[i],add(base,mul(l,d))) for (i,base,l) in [(5,k,1),(6,a,2),(7,k,2),(8,k,3),(9,k,5 if mut else 4)]]))
 # Data: extreme rays and tight masks. After a half-space cut, create all old rays on positive side,
 # all rays on hyperplane, and intersections of all opposite adjacent rays. Exact integer arithmetic.
 signs={1<<i:basis[i] for i in range(m)}
 def rank(rows):
  piv={}
  for y in rows:
   x=y
   for i in range(m):
    if not x[i]:continue
    if i not in piv:piv[i]=x;break
    z=piv[i];x=primitive(sub(mul(z[i],x),mul(x[i],z)))
  return len(piv)
 def cut(R,u,bit):
  signs[bit]=u
  pv=[(dot(x,u),x,T) for x,T in R]
  if all(v>=0 for v,x,T in pv):return R
  if all(v<=0 for v,x,T in pv):
   return [(x,T|bit) for v,x,T in pv if v==0]
  P=[e for e in pv if e[0]>0];N=[e for e in pv if e[0]<0]
  O=[(x,T) for v,x,T in P]+[(x,T|bit) for v,x,T in pv if v==0]
  for a,x,X in P:
   for b,y,Y in N:
    common=X&Y
    if rank(row for k,row in signs.items() if k&common)<m-2:continue
    z=primitive(sub(mul(a,y),mul(b,x)));O.append((z,common|bit))
  return O
 def dfs(R,F,depth):
  if not any(x[0]>0 for x,T in R):counts['empty']+=1;return
  counts['nodes']+=1
  trig={}
  def stat(f):
   if f in trig:return trig[f]
   if f[0]=='a':
    u=f[1];p=[dot(x,u) for x,T in R]
    if min(p)>=0:y=True
    elif max(p)<=0 and not any(x[0] and v==0 for (x,T),v in zip(R,p)):y=False
    else:y=f
   else:
    and_=f[0]=='&'; neutral=True if and_ else False; acc=[]
    for z in f[1:]:
     v=stat(z)
     if v is not neutral:
      if v is (not neutral):y=v;break
      if v not in acc:acc.append(v)
    else:
     y=neutral if not acc else acc[0] if len(acc)==1 else (f[0],*acc)
   trig[f]=y;return y
  residual=[]
  for f in F:
   q=stat(f)
   if q is False:counts['fail']+=1;return
   if q is True:continue
   if q[0]=='&':residual.extend(q[1:])
   else:residual.append(q)
  if not residual:
   raise RuntimeError(('COUNTERMODEL RELAXATION',heights,[x for x,T in R]))
  atoms=[f for f in residual if f[0]=='a']
  bit=1<<(m+depth)
  if atoms:
   u=atoms[0][1]
   dfs(cut(R,u,bit),residual,depth+1)
  else:
   cl=min(residual,key=lambda f:len(f))
   # split atom with high frequency within shortest clause
   while cl[0]!='a':cl=min(cl[1:],key=lambda f:len(f))
   u=cl[1]
   dfs(cut(R,u,bit),residual,depth+1)
   dfs(cut(R,sub(mul(-1,u),t),bit),residual,depth+1)
 init=[(x,((1<<m)-1)^(1<<i)) for i,x in enumerate(basis)]
 dfs(init,fail,0)
 return counts
def comps(n):
 if n==0:yield ()
 for i in range(1,n+1):
  for r in comps(n-i):yield (i,)+r
t0=time.monotonic();grand=Counter();pcs=0
for L in comps(9):
 q=make(L)
 if q is not None:
  pcs+=1;grand.update(q)

print('PASS: chain profiles, logical nodes, rejecting leaves:',pcs,grand['nodes'],grand['fail'])
assert (pcs,grand['nodes'],grand['fail'])==(128,745,201)
# F at (a,m)=(2,2) has terminal step 3 and profile (6,3).
# False conclusion with k+5D (rather than k+4D) must not be certified.
try:make((6,3),True)
except RuntimeError as err:
 assert err.args[0][0]=='COUNTERMODEL RELAXATION'
 print('PASS: mutated conclusion rejected')
else:raise AssertionError('mutant wrongly accepted')

from itertools import combinations
def greedy(c,s):
 z=0
 for u in c[::-1]:
  k,s=divmod(s,u);z+=k
 return z
def canonical(c):
 if len(c)<3:return True
 t=c[-1]+c[-2];best=[0]
 for j in range(1,t):
  val=1+min(best[j-v] for v in c if v<=j);best.append(val)
  if greedy(c,j)!=val:return False
 return True
def word(c):return ''.join('+' if canonical(c[:i]) else '-' for i in range(1,len(c)+1))
def family(a,k,d):return [1,a,k,a+d,k+d,a+2*d,k+2*d,k+3*d,k+4*d]
good=bad=0;badcounts={}
for a in range(2,14):
 for k in (2*a-1,2*a):
  for m in range(2,(a-1 if k==2*a-1 else a)+1):
   d=(m-1)*(2*a-1);c=family(a,k,d);assert word(c)=='+++-----+';good+=1
   for ds in [-1,1]:
    C=family(a,k,d+ds)
    if len(set(C))<9:continue
    w=word(C);assert w!='+++-----+'
    bad+=1;badcounts[w]=1+badcounts.get(w,0)
print(good,bad,badcounts)