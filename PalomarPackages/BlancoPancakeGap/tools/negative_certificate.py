from fractions import Fraction as Q
c=Q(623,1000)
margin=c+c*c-1
assert margin==Q(11129,1000000)
assert 8*c**3+4*c**2-4*c-1 <0
A=[]
H=Q(0)
for n in range(2,128):
 if n>=3:H+=Q(1,n-2)
 S=Q(n-2,n-1)*H;e=1/(n-S)
 if n==2: a=e-c
 else:
  N=n-2-c+e
  assert N>0
  a=(n-1)*e-c-(n-2)*c*c/N-(c*(1+c)/N)**2*sum(Q((n-d-1)**2,(n-d))/(d-1+e) for d in range(2,n-1))
 assert a<0,(n,a)
 A.append((a,n))
maxa,maxn=max(A)
assert maxa< -Q(1,100)
tail=Q(2*(8**2+2),128*127)+Q(8,127*126**2)
assert tail < margin
print('All 126 exact rational checks n=2..127 passed; max A approx',float(maxa),'at n',maxn)
print('Analytic tail upper error',tail,'approx',float(tail),'margin',margin)
