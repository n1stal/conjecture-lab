from fractions import Fraction as Q
for n in range(2,128):
 e=Q(1,4*n);qs=[]
 for d in range(2,n):
  t=Q(d,2)-1+e;N=n-d
  D=t+Q(3,2)+(N-1)*t/(1+t)
  q=Q(1,4)/D
  assert 0<q<=Q(1,6)
  qs.append(q)
 a=Q(1,2)+e+sum((e-q)/(1+e-q) for q in qs)
 assert a>0,(n,a)
assert Q(1,2)+Q(127,513)-Q(6,5)*(Q(1,6)+Q(7,20)+Q(8,129))>0
print("Exact small Schur residual inequalities n2..127 and dyadic tail bound PASS")
