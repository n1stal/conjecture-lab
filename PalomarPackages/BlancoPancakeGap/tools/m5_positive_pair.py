from fractions import Fraction as F
c=F(31,100); d0=1-c
for n in range(3,128):
 e=F(13,20*n)
 R=-c+e
 for d in range(2,n):
  t=d0*d-1+e
  D=t+c+(n-d-1)*t/(1+t)
  q=c*c/D
  assert t>0 and D>0 and 1+e-q>0,(n,d)
  R+=(e-q)/(1+e-q)
 assert R>0,(n,R)
print('positive opposite pair star Schur n=3..127 PASS')
Q=c*c/(d0-F(1,128))*(1+F(100,19)*F(8,128))
assert c*c/(d0*128-1)*(1+1/(2*d0-1))<F(1,20)
R=-c+F(13,20)*F(127)/(F(128)+F(13,20))-F(20,19)*Q
assert R>0,R
print('tail bound exact at 128:',R,'PASS')
