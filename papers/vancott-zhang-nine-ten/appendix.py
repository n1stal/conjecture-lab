from itertools import product
from subprocess import run
def test(w,shape=False):
 n=len(w); w='.'+w; c=['0','1']+['x%d'%i for i in range(2,n+1)]
 def f(k,*v): return '('+' '.join((k,)+v)+')'
 def pair(i,h):return f('+',c[i],c[h])
 def eq(x,y):return f('=',x,y)
 def OR(L):return f('or',*L)
 def AND(L):return f('and',*L)
 S=['(set-logic QF_LIA)']
 def A(t):S.append(f('assert',t))
 for j in range(2,n+1):
  S.append(f('declare-const',c[j],'Int')); A(f('>',c[j],c[j-1]))
 if w[4]=='-':A(f('>=',c[3],'4'))
 for j in range(3,n+1):
  if w[j]=='+':
   for i in range(1,j):
    for h in range(1,i+1):
     v=pair(i,h)
     for l in range(i+1,j+1):
      L=[f('<',v,c[l])]+([f('>=',v,c[l+1])] if l<j else [])
      A(OR(L+[eq(v,pair(l,r)) for r in range(h)]))
  else:
   A(f('<',c[j+1],pair(j,j-1)))
   def bad(i,h):
    v=pair(i,h)
    return AND([f('>=',v,c[j+1])]+[f('distinct',v,pair(j,r))
               for r in range(h)])
   if w[j-1]=='-':
    A(OR([bad(i,h) for i in range(2,j) for h in range(2,i+1)]))
   else:A(OR([f('>',c[j],pair(j-1,j-1)),bad(j-1,j-1)]))
 if shape:
  a,k=c[2:4];d=f('-',c[4],a)
  L=[OR([eq(k,pair(2,2)),eq(f('+',k,'1'),pair(2,2))]),
     f('>=',d,f('-',pair(2,2),'1'))]
  for i,t,r in [(5,k,1),(6,a,2),(7,k,2),(8,k,3),(9,k,4)]:
   L.append(eq(c[i],f('+',t,f('*',str(r),d))))
  A(f('not',AND(L)))
 S.append('(check-sat)')
 return '\n'.join(S)
wild=['--+-+?','-?-+??','-?-??-','-??-+-','?-+-+-']
def queries():
 yield test('+++-----+',True)
 for p in product('+-',repeat=6):
  if any(all(m=='?' or s==m for s,m in zip(p,u)) for u in wild):
   yield test('+++'+''.join(p)+'+')
for s in queries():
 cp=run(['z3','-in'],input=s,text=True,capture_output=True,check=True)
 if cp.stdout.strip()!='unsat' or cp.stderr:raise RuntimeError(cp)
