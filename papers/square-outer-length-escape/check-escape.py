"""A numerical cross-check only. Python >=3.9, standard library.
No computer calculation is needed for the proof. Vertices are
counterclockwise from the first quadrant. All point operations are
on complex numbers; real and imaginary parts mean (u,Y) in charts.
"""
import math

def dot(z,w): return (z.conjugate()*w).real
def cross(z,w): return (z.conjugate()*w).imag

class Rectangle:
    def __init__(self,A,B):
        self.A=A;self.B=B
        self.C=math.hypot(A,B)
        self.vertices=(A+1j*B,-A+1j*B,-A-1j*B,A-1j*B)
        self.k=(math.asinh(A/B)+math.asinh(B/A))/(2*self.C)

    def support(self,x):
        p=[];q=[]
        for v in self.vertices:
            angles=[cross(x-v,w-v) for w in self.vertices if w!=v]
            if min(angles)>0:p.append(v)
            if max(angles)<0:q.append(v)
        assert len(p)==len(q)==1
        return p[0],q[0]

    def step(self,x):
        p,q=self.support(x)
        ell=abs(q-x)
        t=(q-x)/ell
        rho=ell*(abs(x-p)-dot(x-p,t))/cross(x-p,t)
        assert rho>0
        sol=[]
        for w in self.vertices:
            if w==q:continue
            h=dot(t,w-q);g=cross(t,w-q)
            assert g>0
            L=(h+math.sqrt(abs(w-q)**2+2*rho*g))/(2+g/rho)
            z=q+L*t
            if self.support(z)==(q,w):
                sol.append(z)
        assert len(sol)==1
        return sol[0]

    def start(self,m,z):
        return (m+z.real+2)/self.k+self.A*(1+z.imag)/2+1j*self.B*z.imag

    def finish(self,m,z):
        assert z.real>self.B and abs(z.imag)<self.A
        Y=z.imag/self.A
        return self.k*z.real-2-self.k*self.B*(1+Y)/2-m+1j*Y

    def slow(self,m,z):
        x=self.start(m,z)
        for _ in range(m+1):
            y=self.step(x)
            assert abs(y.real)>self.A and abs(y.imag)>self.B
            assert abs(self.step(y.conjugate()).conjugate()-x)<1e-8
            x=y
        return self.finish(m,1j*(-1)**m*self.step(x))

    def fast(self,m,z):
        w=self.step(self.start(m,z))
        b=self.vertices[0]
        a=(abs(w-b)+abs(w+b))/2
        h=math.sqrt(a*a-self.C*self.C)
        e=b/self.C
        q=dot(1j*e,w)/h/(1+dot(e,w)/a)
        q*=math.exp(-m*math.log1p(2*self.C/(a-self.C)))
        t=2*math.atan(q)
        w=e*complex(a*math.cos(t),h*math.sin(t))
        return self.finish(m,1j*self.step(w))

    def lin(self,m,z):
        y=z.imag+2*z.real
        return complex(z.real-self.k*self.B*y,y)

def six(X,Y,z,m,f):
    peak=abs(z.imag)
    for i in range(6):
        z=f(X if i%2==0 else Y,m+i//3,z)
        if i%3==2:z-=1
        peak=max(peak,abs(z.imag))
    return z,peak

def test(A,B):
    X=Rectangle(A,B);Y=Rectangle(B,A)
    f=lambda z:six(X,Y,z,0,Rectangle.lin)[0]
    v=f(0);a=f(1)-v;b=f(1j)-v
    assert abs(cross(a,b)-1)<1e-12 and 0<a.real+b.imag<2
    z=complex(cross(v,1j-b),cross(1-a,v))/cross(1-a,1j-b)
    assert abs(f(z)-z)<1e-12
    peak=six(X,Y,z,0,Rectangle.lin)[1]
    assert peak<1
    err=0.0
    for m in (251,500,999):
        for delta in (0j,0.001,-0.001j):
            slow=six(X,Y,z+delta,m,Rectangle.slow)[0]
            fast=six(X,Y,z+delta,m,Rectangle.fast)[0]
            err=max(err,abs(slow-fast))
    assert err<1e-7
    points=[six(X,Y,z,m,Rectangle.fast)[0] for m in (2000,4000,8000)]
    # First error should shrink by 2 and the linearly extrapolated one by 4.
    assert 1.9<abs((points[0]-z)/(points[1]-z))<2.1
    assert 3.8<abs((2*points[1]-points[0]-z)/(2*points[2]-points[1]-z))<4.2
    N=3000
    x=z;ns=0
    for m in range(500,500+2*N,2):
        x,p=six(X,Y,x,m,Rectangle.fast)
        assert p<1
        ns+=6*m+15
    print(f'{A,B}: center={z} peak={peak:.6f} largest direct error={err:.2g}; '
          f'{N} six-sector advances (equivalent to {ns} steps); end={x}')

if __name__=="__main__":
    for A,B in [(1,1),(1.01,1),(1,1.01),(3,3)]:
        test(A,B)
