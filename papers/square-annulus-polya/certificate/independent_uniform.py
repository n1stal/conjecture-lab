from math import isqrt
from functools import lru_cache
I=256
@lru_cache(None)
def modes(A,B,p,q):
    if min(A,B)==0:return 0
    # index each first-axis wave, then exact floor maximum along second;
    # p,q in {0,1,2} are the allowed doubly-scaled lowest indices.
    ans=0
    for m in range(p,A//I+1,2):
        J=isqrt((B*B*(A*A-(I*m)**2))//((I*A)**2))
        if J>=q:ans+=(J-q)//2+1
    return ans
def cap(S,U,withmass):
    t=S-U; assert t>0
    z=0
    for x in range(2):
      for y in range(2):
        h=modes(S,S,x+1,y+1)-modes(U,U,x+1,y+1)
        l=modes(U,t,x,2);b=modes(U,t,y,2)
        h=min(h,modes(S,t,x+1,1)+b,modes(S,t,y+1,1)+l,l+b+modes(t,t,1,1))
        if withmass and x==y==1 and 6*U>S and (20*I**2-S**2)*6*S*S+I**2*(6*U-S)*(12*U-S)>0:h=min(h,2)
        z+=h
    return z
for withmass in [True,False]:
    bad=[];tested=0
    for i in range(256):
      s=I+20*i; S=s+20
      for j in range(256):
        u=14*j;U=u+14
        if 3*u>2*S:continue
        tested+=1
        z=cap(S,u,withmass)
        if z>0 and z*400000*I*I>=314159*(s*s-U*U):bad.append((s,S,u,U,z))
    print("ALL FINE CELLS",withmass,tested,bad)
# thin recursion, count first corner component directly from lattice on each quadrant row
I=1024
nn=ok=0;least=10**30;maxd=0
def thin(p,q,d):
  global nn,ok,least,maxd
  nn+=1; maxd=max(d,maxd)
  m=isqrt(q//I)
  fI=sum(isqrt((q-I*j*j)*I-1)+1 if q>I*j*j else 0 for j in range(1,m+1))
  c=sum((isqrt((4*q)//I-x*x)+1)//2 for x in range(1,isqrt(4*q//I)+1,2))
  margin=5*314159*p-400000*(4*fI+I*(m+c))
  if margin>0:ok+=1;least=min(least,margin);return
  assert q>p+1; k=(p+q)//2;thin(p,k,d+1);thin(k,q,d+1)
thin(512,65536*1024,0)
print("THIN",nn,ok,maxd,least)
