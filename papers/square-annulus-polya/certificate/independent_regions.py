from math import isqrt
from collections import deque
from functools import lru_cache
p=314159
D=256
@lru_cache(None)
def modes(A,B,i,j):
    if min(A,B)<=0:return 0
    return sum(max(0,(isqrt(B**2*(A**2-(D*n)**2)//(A*D)**2)-j)//2+1) for n in range(i,A//D+1,2))
def parity_bounds(S,U,restrict=True):
    T=S-U
    for a in range(2):
        for b in range(2):
            n=min(modes(S,S,1+a,1+b)-modes(U,U,1+a,1+b),
                modes(S,T,1+a,1)+modes(U,T,b,2),modes(S,T,1+b,1)+modes(U,T,a,2),
                modes(U,T,a,2)+modes(U,T,b,2)+modes(T,T,1,1))
            if restrict and a==b==1 and 6*U>S and (20*D*D-S*S)*6*S*S + D*D*(6*U-S)*(12*U-S)>0:n=min(n,2)
            yield n
def handle_panel(mass=True):
    todo=deque([(D,21*D,0,14*D,0)])
    seen=certified=depth=0;bad=[]
    while todo:
        a,b,c,d,h=todo.popleft()
        if 3*c>2*b:continue
        seen+=1
        depth=max(depth,h)
        n=sum(parity_bounds(b,c,mass))
        if n==0 or 400000*D**2*n < p*(a*a-d*d):certified+=1;continue
        if h>=8:bad.append((a,b,c,d,n));continue
        m=(a+b)//2;z=(c+d)//2
        todo.extend((l,r,i,j,h+1) for l,r in [(a,m),(m,b)] for i,j in [(c,z),(z,d)])
    return seen,certified,depth,bad
def thin(d=1024,corner_factor=1,maxR2=65536):
    todo=deque([(d//2,maxR2*d,0)])
    total=cert=depth=0; margin=None;witness=None
    while todo:
        lo,hi,h=todo.popleft();total+=1;depth=max(depth,h)
        m=isqrt(hi//d)
        upper=sum(1+isqrt((hi-i*i*d)*d-1) if hi>i*i*d else 0 for i in range(1,m+1))
        C=sum((1+isqrt((4*hi)//d-i*i))//2 for i in range(1,isqrt(4*hi//d)+1,2))
        Fnum=5*p*lo-1600000*upper-400000*d*(m+corner_factor*C)
        if Fnum>0:
            cert+=1
            if margin is None or Fnum<margin:margin=Fnum;witness=(lo,hi)
        else:
            if hi-lo<=1:return 'REJECT',lo,hi
            mid=(lo+hi)//2;todo.extend([(lo,mid,h+1),(mid,hi,h+1)])
    return total,cert,depth,margin,witness
if __name__=='__main__':
    print("thick low",handle_panel())
    print("mass disabled",handle_panel(False))
    print("thin",thin())
    print("thin independent finer radicands",thin(4096))
    print("thin double-corner rejection",thin(corner_factor=2,maxR2=1))
