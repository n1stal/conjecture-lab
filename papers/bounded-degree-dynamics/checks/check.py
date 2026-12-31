"""Finite checks for BDD boundary reduction; short toy clock/P to permit exhaustive tests.
The proof uses larger L and P for separation; toy checks only test construction mechanics."""
from itertools import product
from math import lcm
from random import Random

def make_word(j,a,b):
    if j==0:return [(a,b)]
    return make_word(j-1,a,j+1)+make_word(j-1,j+1,b)+make_word(j-1,a,j+1)

def setup(C,x,idx):
    n=(len(C)).bit_length()-1;m=n+1;width=m*(m+2)
    M=3**m;W=make_word(m,0,1)
    K=(2,3,7) if 4*M+4<42 else (5,7,11)
    L=lcm(*K); assert L>=4*M+4
    marker=4;mask=(1<<m)-1;dmask=(1<<width)-1
    crt=[(L//r)*pow(L//r,-1,r) for r in K]
    def phase(clock):
        positions=[]
        for r,ring in zip(K,clock):
            if ring.count(1)!=1 or any(v not in (0,1) for v in ring): return None
            positions.append(ring.index(1))
        return sum(a*b for a,b in zip(crt,positions))%L
    def make_clock(t):
        return tuple(tuple(1 if j==t%r else 0 for j in range(r)) for r in K)
    def clock_step(clock):
        return tuple(r[-1:]+r[:-1] for r in clock)
    assert all(phase(make_clock(t))==t and clock_step(make_clock(t))==make_clock((t+1)%L) for t in range(L))
    ops=[]
    for op in ("add","sub"):
        ops += ["A"]+W+[op]+list(reversed(W))
    assert len(ops)==4*M+4
    def live(z,t):
        if t>=len(ops):return z
        op=ops[t]
        if op=="A":
            return z^(1<<width) if z&dmask==x else z
        if op in ("add","sub"):
            if ((z>>(m+n))&1) and ((z>>width)&1):
                c=(z>>(width+1))&(marker-1)
                c=(c+(1 if op=="add" else -1))%marker
                return (z&((1<<(width+1))-1))|(c<<(width+1))
            return z
        a,b=op
        u=(z>>(a*m))&mask
        new=C[u&((1<<n)-1)] | (((u>>n)|((u>>idx)&1))<<n)
        return z^(new<<(b*m))
    def whole(z,t):
        for j in range(L):z=live(z,(t+j)%L)
        return z
    def step_qary(clock,ls):
        t=phase(clock)
        newclock=clock_step(clock)
        if t is None or any(v not in (0,1) for v in ls):return newclock,ls
        z=sum(v<<i for i,v in enumerate(ls));z=live(z,t)
        return newclock,tuple((z>>i)&1 for i in range(len(ls)))
    y=x;ans=False
    for _ in range(1<<n):ans |= bool(y&(1<<idx));y=C[y]
    return width,L,marker,phase,make_clock,clock_step,whole,step_qary,ans

count=0;randomchecks=0;periodchecks=0
R=Random(471)
for C in product(range(2),repeat=2):
 for x in range(2):
  width,L,P,phase,mk,advance,whole,step_qary,answer=setup(C,x,0)
  for z in range(1<<(width+3)):
   assert (whole(z,0)!=z)==(answer and z&((1<<width)-1)==x)
   count+=1
  for _ in range(400):
   z=R.randrange(1<<(width+3));t=R.randrange(L)
   if not answer:assert whole(z,t)==z
   live=tuple((z>>i)&1 for i in range(width+3))
   if R.randrange(2):
    live=list(live);live[R.randrange(len(live))]=2;live=tuple(live)
   clk=mk(t)
   if R.randrange(2):
    clk=list(clk);ring=list(clk[0]);ring[R.randrange(len(ring))]=2;clk[0]=tuple(ring);clk=tuple(clk)
   old=clk,live;newclk,newlive=step_qary(*old)
   assert newclk==advance(clk)
   if phase(clk) is None or 2 in live:assert newlive==live
   randomchecks+=1
  # Exact acceptance period PL and rejection period L including clock coordinates.
  for b in (0,1):
   for c in range(P):
    z=x|(b<<width)|(c<<(width+1))
    ls=tuple((z>>i)&1 for i in range(width+3))
    start=(mk(0),ls);cur=start
    for t in range(1,L*P+1):
     cur=step_qary(*cur)
     if cur==start:break
    assert cur==start and t==L*(P if answer else 1)
    periodchecks+=1
print("Exhaustive all 1-bit maps/start/dirty binary phase-zero states:",count)
print("Random phase/ternary invalid live and clock checks:",randomchecks)
print("Exact full state orbit-period checks:",periodchecks)
