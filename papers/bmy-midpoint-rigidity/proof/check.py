"""Independent supplementary controls; no external modules or data."""
from fractions import Fraction as Q
from math import gcd, hypot, cos, sin, sqrt, atan2, pi

def main():
    nder = 0
    for v in range(2,56):
        c, L = Q(v*v-1,v*v+1), Q(2*v,v*v+1)
        assert c*c+L*L==1
        for sign in (-1,1):
            t=sign*L
            for curvature in (-1,0,1,3):
                # F(x,y)=x*x+y*y-1+curvature*(x-c)^2.
                # At (c,t), F_t and F_h use (dx/dh,dy/dh)=(t,0).
                Fx,Fy=2*c+2*curvature*(c-c),2*t
                assert Fy and -Fx*t/Fy==-c
                nder+=1
    print(f"{nder} signed endpoint derivative checks: all -rho.")
    n=0
    for d in range(3,121):
        for k in range(1,(d+1)//2):
            if gcd(k,d)!=1: continue
            period=2*d//gcd(k,2*d)
            grid={(j*k)%(2*d) for j in range(period)}
            even={(2*j*k)%(2*d) for j in range(d)}
            odd={((2*j+1)*k)%(2*d) for j in range(d)}
            assert grid==even|odd
            assert all((v+k)%(2*d) in grid and (v-k)%(2*d) in grid for v in grid)
            n+=1
    print(f"{n} primitive rational grids through denominator 120: closure and orbit coverage exact.")
    # Circle control: G(h)=-2*c*h/(1+h*h). At c=0 there is no slope signal.
    assert -2*Q(0)*Q(1,10)/(1+Q(1,10)**2)==0
    theta=pi/16; rho=1/sqrt(2)
    def G(eps):
        def r(x): return 1+eps*(1-cos(8*x))
        for j in range(8):
            assert abs(r(j*pi/4)-1)<1e-14 and abs(8*eps*sin(2*j*pi))<1e-14
        assert (1-2*abs(eps))**2-(1+2*abs(eps))*64*abs(eps)>0 # positive curvature numerator
        h=8*eps*sin(8*theta)/r(theta)
        def res(t):
            x,y=rho*r(theta)+h*t,t
            return hypot(x,y)-r(theta+atan2(y,x))
        def root(lo,hi):
            assert res(lo)*res(hi)<0
            neg=res(lo)<0
            for _ in range(65):
                mid=(lo+hi)/2
                if (res(mid)<0)==neg: lo=mid
                else: hi=mid
            return (lo+hi)/2
        return root(-1.3,0)+root(0,1.3)
    eps=1e-6
    D=(G(eps)-G(-eps))/(2*eps)
    assert abs(D+8*sqrt(2))<1e-6, D
    print(f"Eight-contact negative control: derivative {D:.6f}; analytic -8*sqrt(2) = {-8*sqrt(2):.6f}.")
if __name__=='__main__': main()
