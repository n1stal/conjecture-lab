"""Exact lower witness and equality-face and group coverage checks; run after verify.py."""
import sys,gzip,json,itertools, fractions
C=json.loads(gzip.open(sys.argv[1],'rb').read()); R=range(5)
def ck(t): 
 if not t:raise ValueError('failed equality control')
def add(x,y):return (x[0]+y[0],x[1]+y[1])
def mul(x,y):return (x[0]*y[0]-15*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def conj(x):return (x[0],-x[1])
def neg(x):return (-x[0],-x[1])
def rep(i,a):return (-2,0) if i==a else (3,1 if (i-a)%5 in [1,4] else -1)
def norm(x):return mul(x,conj(x))[0]
for i in R:
 for j in R:
  tot=(0,0)
  for k in R:tot=add(tot,mul(rep(i,k),conj(rep(j,k))))
  ck(tot==(100*(i==j),0))
w=0
for i in R:
 j,k=(i-1)%5,(i+1)%5;a,b=(i-2)%5,(i+2)%5
 delta=add(mul(rep(j,a),rep(k,b)),neg(mul(rep(j,b),rep(k,a))))
 ck(norm(delta)==2160)
 w+=norm(delta)
ck(25*w==27*10000)
def rank(M):
 from fractions import Fraction as F
 M=[[F(x) for x in row] for row in M]; d=0
 for j in range(len(M[0])):
  a=next((i for i in range(d,len(M)) if M[i][j]),None)
  if a is None:continue
  M[d],M[a]=M[a],M[d]
  for i in range(d+1,len(M)):
   if M[i][j]:
    c=M[i][j]/M[d][j]
    M[i]=[v-c*t for v,t in zip(M[i],M[d])]
  d+=1
 return d
def trans(x,a,b,c):
 i,j=divmod(x%25,5);i=(a*i+b)%5;j=(a*j+b)%5
 if a not in [1,4]:i,j=j,i
 return 5*i+j+25*((x//25+c)%2)
def mval(m):
 p=(1,0)
 for x in m:
  v=rep(*divmod(x%25,5));p=mul(p,conj(v) if x>=25 else v)
 return p
neutral={tuple()}|{(x,25+x) for x in range(25)}
pairs={(i,j):{(5*i+k,25+5*j+k) for k in R} for i in R for j in R if i!=j}
seen=set();n_ok=False
for mon,K,_,_,_ in C['blocks']:
 if len(K) not in (3,25):continue
 for a,b,c in itertools.product(range(1,5),R,range(2)):
  mm=[tuple(sorted(trans(x,a,b,c) for x in word)) for word in mon];setm=set(mm)
  pair=next((p for p,z in pairs.items() if setm==z),None)
  if not (setm==neutral or pair is not None):continue
  ck(rank(K)==len(K)==len(mm)-(1 if setm==neutral else 2))
  # For neutral block scale constant moment by 100 to the same denominator as all degree-two terms.
  vals=[mval(m) if m else (100,0) for m in mm]
  for col in zip(*vals):
   ck(all(sum(x*y for x,y in zip(row,col))==0 for row in K))
  if pair is not None:seen.add(pair)
  else:n_ok=True
ck(n_ok and len(seen)==20)
for i,j in pairs:
 z=[mul(rep(i,k),conj(rep(j,k))) for k in R]
 mid=(3*(i+j))%5
 ck(z[mid]==(24,0) and {z[i],z[j]}=={(-6,-2),(-6,2)})
 # Pairwise phase distinction modulo pi, hence no 2x2 subdeterminant zero and ratio cannot be real up to a phase.
 for x,y in itertools.combinations(z,2):ck(mul(x,conj(y))[1]!=0)
print('PASS: 25 orthogonality entries, all 5 witness minor squares 2160/10000, rank-25 neutral face, rank-3 row-pair faces for all 20 ordered pairs, all 200 phase distinctness checks.')
