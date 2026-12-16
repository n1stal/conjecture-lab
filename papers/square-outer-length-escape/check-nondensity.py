import mpmath as mp
mp.mp.dps=60
mpm=mp.mpf
dot=lambda a,b:mp.re(mp.conj(a)*b)
cross=lambda a,b:mp.im(mp.conj(a)*b)
J=mp.j
def root(z,p,q,w):
    d=(q-z)/abs(q-z)
    rho=abs(q-z)*(abs(z-p)-dot(z-p,d))/cross(z-p,d)
    h=dot(d,w-q);g=cross(d,w-q)
    return q+d*(h+mp.sqrt(abs(w-q)**2+2*rho*g))/(2+g/rho)
def geom(A=1,B=1,n=4):
    A,B=mpm(A),mpm(B)
    b,top=A+J*B,B+J*A
    C=abs(b);E=b/C;R=J
    k=(mp.asinh(A/B)+mp.asinh(B/A))/(2*C)
    if n!=4:
        top=b;R=mp.exp(J*mp.pi*2/n);k=mp.asinh(A)/C
    def f(z,m):
        u,Y=mp.re(z),mp.im(z)
        x=(m+u+2)/k+A*(1+Y)/2+J*Y*B
        w=root(x,mp.conj(b),b,-b)
        a=(abs(w-b)+abs(w+b))/2
        B2=mp.sqrt(a*a-C*C)
        Q=(dot(J*E,w)/B2)/(1+dot(E,w)/a)
        t=2*mp.atan(Q*mp.exp(-m*mp.log1p(2*C/(a-C))))
        w=R*E*(a*mp.cos(t)+J*B2*mp.sin(t))
        out=root(w,-mp.conj(top),mp.conj(top),top)
        y=mp.im(out)/mp.im(top);return k*mp.re(out)-2-k*mp.re(top)*(1+y)/2-m+J*y
    def lin(z):
        y=mp.im(z)+2*mp.re(z);return mp.re(z)-k*mp.re(top)*y+J*y
    return k,f,lin

mu,f,l=geom()
def coord(z,m):
    X=(m+mp.re(z)+2)/mu+(1+mp.im(z))/2
    x=X+mp.j*mp.im(z)
    b=1+J
    w=root(x,mp.conj(b),b,-b)
    a=(abs(w-b)+abs(w+b))/2
    return mu*a-2-m-2*mu/(3*a)+J*mp.im(z)
def target(m):
    L=mu-mu**2/(2*m)
    h=1/(L*(3-2*L))
    return mp.findroot(lambda u:mp.re(coord(u-J,m))-L*(1-h)/2,0)-J
def run(m,N):
    z=target(m)
    print('start',m,mp.nstr(z,14))
    near=(1,0)
    for j in range(1,N+1):
        z=f(z,m)
        if j%3==2:m+=1;z-=1
        y=float(mp.im(z))
        assert abs(y)<1
        if y<near[0]:near=(y,j)
    print('nearest',near)

# First correction test and several reverse-cut launches.
for n in (1000,10000,100000):
    for z in (0., .13-.21j,-.31+.37j):
        v,Y=mp.re(coord(z,n)),mp.im(z)
        V=coord(f(z,n),n)
        ell=mu-mu**2/(2*n)
        assert abs(mp.im(V)-Y-2*v)*n*n<10
        assert abs(mp.re(V)-v+ell*mp.im(V))*n*n<10
for n in (5,10,100,500):run(n,500)
