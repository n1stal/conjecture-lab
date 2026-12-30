from fractions import Fraction as Q
from itertools import product
from math import log
A='0123123123'
B='0123123123012312312312'
def test(r,shift,kmax):
 a=1/r;b=a*(1-a)
 ts=(r**4-2*r**2+3*r-1)/(r-1)**2;t=ts+shift;T=t+1
 # recovered return maps in x and physical side-1 coordinate v
 xm={A:(-r,r),B:(-1/b,1/b)}
 vm={A:(-a,T/r),B:(-b,(2*r-1)*T/r**2)}
 def fix(seq,m):
  c,d=1,0
  for s in seq:
   c0,d0=m[s]
   c,d=c*c0,d*c0+d0
  return d/(1-c)
 def value(e,d,n): return ((n,r*(1-n)),(n,0),(T-n,n),(0,n))[e]
 nr=[(0,1),(1,T),(0,T),(r,T)]
 def proj(j,v):x,y=v;return (r*x+y,y,x+y,x)[j]
 def trace(e,f,x,v,n):
  out=[str(e),str(f)]
  for _ in range(n):
   key=proj(f,value(e,0,x));hits=[]
   for h,(lo,hi) in enumerate(nr):
    if h==e:continue
    k0=proj(f,value(h,0,0));k1=proj(f,value(h,0,1))
    if k0==k1:continue
    m=(key-k0)/(k1-k0)
    if lo<m<hi:hits.append((h,m))
   if len(hits)!=1:return None
   (h,m),=hits;out.append(str(h));e,f,x,v=f,h,v,m
  return ''.join(out),x,v
 nn=0;npts=0
 for k in range(1,kmax+1):
  for seq in product((A,B),repeat=k):
   x=fix(seq,xm);v=fix(seq,vm);word=''.join(seq);test=trace(0,1,x,v,len(word))
   if shift<=0 and seq==(A,B):
    assert test is None or test[0]!=word+'01';return f'negative control AB excluded, v_A={v}, v_B={(T-v)/r}'
   if shift>0:
    assert test==(word+'01',x,v),(seq,r,shift,x,v,test);nn+=1;npts+=len(word)
 return nn,npts
for r in [Q(101,100),Q(4,3),Q(2),Q(17,4),Q(13)]:
 for h in [Q(1,111),Q(1),Q(30)]:
  print(r,h,test(r,h,6))
print('threshold',test(Q(2),Q(0),2),test(Q(2),Q(-1,30),2))
hlo,hhi=0.,1.
for _ in range(80):
 h=(hlo+hhi)/2
 if 2.718281828459045**(-10*h)+2.718281828459045**(-22*h)>1:hlo=h
 else:hhi=h
print('billiard entropy lower',h)
