from fractions import Fraction as Q
import json
# Exact reduced tail n=22..255:
for n in range(22,256):
 e=Q(1,n);w=Q(1,2)/(Q(3,2)+e);ps=Q(0);R=-Q(1,2)+e
 for d in range(2,n):
  t=Q(d,2)-1+e;p=t/(t+Q(3,2))
  D=t+Q(1,2)+(n-d-1)*p+ps/2+((n-3)*w/2 if d==2 else -w)
  assert D>0
  q=Q(1,4)/D
  assert 1+e-q>0
  R+=(e-q)/(1+e-q);ps+=p
 assert R>0,(n,R)
assert -Q(1,2)+Q(255,257)-Q(100,99)*(Q(2,253)+Q(32,101)*(1+Q(27,256)))>0
# For 7..21, exact rational pair supersolution and negative endpoint Rayleigh witness.
data=json.load(open('m6_lower_witness.json'))
for n,la_num,la_den,u,v in data:
 la=Q(la_num,la_den);d=range(1,n+1)
 ev=sum(u[i-1]*u[j-1]*(Q(i*(i==j))+int(i+j>=n+1)-la*(i==j)) for i in d for j in d)
 assert ev<0
 pairs=[(a,b) for b in range(2,n+1) for a in range(1,b)];ix={p:i for i,p in enumerate(pairs)}
 assert len(v)==len(pairs) and min(v)>0
 for i,(a,b) in enumerate(pairs):
  r=(n-la)*v[i]
  for k in range(1,n+1):
   x=k+1-a if a<=k else a;y=k+1-b if b<=k else b
   r-=(Q(1,2) if a<=k<b else 1)*v[ix[tuple(sorted((x,y)))]]
  assert r>0,(n,a,b,r)
print('m6 positive pair lower bound vs negative endpoint: exact n7..255 and analytic tail conditions PASS')
