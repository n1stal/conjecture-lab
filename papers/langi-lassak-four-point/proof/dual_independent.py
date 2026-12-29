from fractions import Fraction as Q
import itertools,json
from collections import Counter
from pathlib import Path
a=json.loads(Path(__file__).with_name("dual.json").read_text())
P=[(-8,0),(0,-1),(8,0),(5,4),(0,8),(-5,4)]
fac=[(-1,-8),(1,-8),(-4,3),(4,3),(-4,5),(4,5)]
M=[(1,8),(4,3),(4,5)]
def h(f):return max(f[0]*x+f[1]*y for x,y in P)
def v(z,yp,pre):
 pts=[(z[2*i],z[2*i+1]) for i in range(4)]
 S=[h((n,m))-n*x-m*y for x,y in pts for n,m in fac]
 S += [pts[j+1][0]-pts[j][0] for j in range(3)]
 S += [pts[j][1]-pts[i][1] for i,j in zip(yp,yp[1:])]
 for (i,j),kid in zip([(0,1),(1,2),(2,3),(0,2),(1,3),(0,3)],pre):
  n,m=M[int(kid)];sig=1 if yp.index(i)<yp.index(j) else -1
  S.append(n*(pts[j][0]-pts[i][0])+m*sig*(pts[j][1]-pts[i][1])-((h((n,m))+h((-n,-m)))//2)*z[8])
 return S
def check(term,data):
 yp,pre=term.split(':');yp=list(map(int,yp))
 def evalat(z):
  s=v(z,yp,pre)
  return z[-1]+sum(Q(num,den)*s[row] for row,num,den in data)
 if any(n<0 or d<=0 for i,n,d in data):return False
 G=evalat([0]*9)
 return G<=Q(16,13) and all(evalat([int(i==j) for i in range(9)])==G for j in range(9))
assert all(check(key,data) for key,data in a.items())
order=[''.join(p) for p in itertools.permutations('0123')]
leaves=[''.join(s) for s in itertools.product('012',repeat=6)]
used=Counter()
for o,s in itertools.product(order,leaves):
 keys=[o+':'+s[:i] for i in range(7) if o+':'+s[:i] in a];assert len(keys)==1;used[keys[0]]+=1
assert set(used)==set(a)
k=next(k for k in a if any(n>0 for _,n,d in a[k]));d=[z.copy() for z in a[k]]
j=next(i for i,(_,n,_) in enumerate(d) if n>0);d[j][1]=-d[j][1];assert not check(k,d)
d=[z.copy() for z in a[k]];d[j][1]+=1;assert not check(k,d)
print(len(a),sum(used.values()),'unique coverage; 10 affine evaluations x 1092 certificates; two corruptions rejected.')
