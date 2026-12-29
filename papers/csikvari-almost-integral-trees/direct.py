"""SymPy characteristic polynomials from independent explicitly specified edge sets."""
from sympy import Matrix, zeros, symbols, factor
x=symbols('x')
a=[(0,1),(0,2)]+[(i,j) for i in [1,2] for j in [2*i+1,2*i+2]]
a+= [(i,j) for t,i in enumerate([0,3,4,5,6]) for j in [7+2*t,8+2*t]]
b=[(0,i) for i in range(1,5)]+[(i,i+4) for i in range(1,5)]
b+=[(5+i,9+3*i+j) for i in range(4) for j in range(3)]
for E,n,F in [(a,17,x**7*(x*x-2)**3*(x*x-4)*(x*x-6)),(b,21,x**11*(x*x-2)*(x*x-4)**3*(x*x-6))]:
    assert len(set(E))==n-1
    A=zeros(n)
    for i,j in E:A[i,j]=A[j,i]=1
    P=A.charpoly(x).as_expr()
    assert (P-F).expand()==0
    print(n,factor(P))
print("PASS")
