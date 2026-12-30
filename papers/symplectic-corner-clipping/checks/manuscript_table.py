"""Verify the table printed in paper.tex itself, independent of symbol names in R2 controls."""
from pathlib import Path
import re
import sympy as S
p=Path(__file__).resolve().parents[1]/'paper.tex'
t=p.read_text()
r,T,x,v=S.symbols('r T x v',positive=True)
a=1/r;b=a*(1-a);d=r*(1-x);s=(T-v)/r;e=r*(1-d);q=S.symbols('z')
env=dict(r=r,T=T,x=x,v=v,a=a,b=b,d=d,s=s,e=e)
sides=((q,r*(1-q)),(q,S.Integer(0)),(T-q,q),(S.Integer(0),q))
fs=[lambda X,Y:r*X+Y,lambda X,Y:Y,lambda X,Y:X+Y,lambda X,Y:X]
U,V=re.findall(r'([UV])=\\texttt\{([0-3]+)\}',t)
U,V=U[1],V[1]
content=t[t.index(r'\text{indices}'):t.index(r'\end{array}')];word='';zs=[]
for line in content.splitlines():
 m=re.match(r'\s*\d+\\text\{--\}\d+\s*&\s*([0-3]+)\s*&\s*(.*?)\\\\',line+'\\\\')
 if not m: continue
 word+=m[1]
 for item in m[2].replace('\\','').replace('T(a+b)','T*(a+b)').replace('-bv','-b*v').split(','):
  zs.append(S.sympify(item.strip(),locals=env))
assert word==V+'01' and word[:12]==U+'01' and len(zs)==24
for i in range(len(word)-2):
 h,j,k=map(int,word[i:i+3]);f=fs[j]
 z1=f(*sides[h]).subs(q,zs[i]);z2=f(*sides[k]).subs(q,zs[i+2]);assert S.cancel(z1-z2)==0,i
u=S.symbols('u')
for i,c,off in [(10,a,a),(22,b,a+b)]:
 assert S.cancel(zs[i]-(1-x)/c)==0
 assert S.cancel(zs[i+1].subs(v,T*u)/T-(off-c*u))==0
l=(r-1)**2/(r**3-r+1);h=1-r*l
assert S.factor(a*(1-h)-l)==0 and S.factor(a+b-b*l-h)==0
assert S.factor(r/l-(r+r*r)-r**3/(r-1)**2)==0
assert S.factor(l/r-(r-1)**2/(r*(r**3-r+1)))==0
print("Printed manuscript: 24 table coordinates; 22 exact chord identities; 4 returns; both hull identities; depth normalization: PASS.")

