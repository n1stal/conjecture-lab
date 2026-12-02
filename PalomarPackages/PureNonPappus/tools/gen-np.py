import sympy as s,itertools
x=s.symbols('x'); I=s.eye(2); O=s.zeros(2); A=s.diag(x,x*x); B=s.Matrix([[0,x],[x,0]]); P=(x-1)*(x*x-1); Q=x**3; adjA=s.diag(x*x,x); adjAI=s.diag(x*x-1,x-1)
V=[s.Matrix.vstack(O,I,O),s.Matrix.vstack(I,I,O),s.Matrix.vstack(A,I,O),s.Matrix.vstack(O,O,I),s.Matrix.vstack(I,O,I),s.Matrix.vstack(B,O,I),s.Matrix.vstack(I,I,I),s.Matrix.vstack(Q*B,adjA*B,Q*I),s.Matrix.vstack(adjAI*(B-I)+P*B,adjAI*(B-I),P*I)]
def lst(a):
 p=s.Poly(s.expand(a),x); return '[]' if not p else '['+','.join(map(str,p.all_coeffs()[::-1]))+']'
def mat(a):return '!['+','.join('!['+','.join(lst(z) for z in a.row(i))+']' for i in range(a.rows))+']'
G=[];D=[]
for ijk in itertools.combinations(range(9),3):
 N=s.Matrix.hstack(*(V[i] for i in ijk)); det=s.Poly(N.det(method='domain-ge'),x)
 if det:
  assert abs(det.LC())==1
  G.append((ijk,det.as_expr(),N.adjugate(method='domain-ge')))
 else:
  L=N[:,:4]; R=L.gauss_jordan_solve(N)[0]; denom=s.Poly(s.lcm([s.denom(s.cancel(z)) for z in R]),x).monic().as_expr(); coeff=R.applyfunc(lambda z:s.cancel(z*denom)); assert all(s.Poly(z,x).domain==s.ZZ for z in coeff)
  D.append((ijk,denom,coeff))
with open('NPGenericData.lean','w') as f:
 f.write('''module
public import IntPolyCert
public import NPBlockData
@[expose] public section
namespace PureMulti
open Matrix

def npGenTable : Fin 6 → Fin 18 → List ℤ :=\n  ''')
 f.write(mat(s.Matrix.hstack(*V))+'\n')
 f.write('''
def npGenBlockPoly (i:Fin 9)(a:Fin 6)(b:Fin 2):List ℤ:=npGenTable a ⟨2*i.val+b.val,by omega⟩
def npGenTriplePoly (i j k:Fin 9)(a c:Fin 6):List ℤ:=npGenBlockPoly (npTripleChoice i j k (npTripleIndex c).1) a (npTripleIndex c).2

def npGeneric {K:Type*}[CommRing K](x:K)(i:Fin 9):Matrix (Fin 6) (Fin 2) K:=fun a b=>ipEval x (npGenBlockPoly i a b)
def npGenericTriple {K:Type*}[CommRing K](x:K)(i j k:Fin 9):Matrix (Fin 6) (Fin 6) K:=fun a c=>ipEval x (npGenTriplePoly i j k a c)

def npGenDet (i j k:Fin 9):List ℤ:=match i.val,j.val,k.val with\n''')
 for ijk,d,N in G:f.write('  | '+', '.join(map(str,ijk))+' => '+lst(d)+'\n')
 f.write('  | _,_,_ => []\n\ndef npGenAdj (i j k:Fin 9):Fin 6→Fin 6→List ℤ:=match i.val,j.val,k.val with\n')
 for ijk,d,N in G:f.write('  | '+', '.join(map(str,ijk))+' => '+mat(N)+'\n')
 f.write('  | _,_,_ => fun _ _=>[]\n\ndef npGenBadDenom (i j k:Fin 9):List ℤ:=match i.val,j.val,k.val with\n')
 for ijk,d,N in D:f.write('  | '+', '.join(map(str,ijk))+' => '+lst(d)+'\n')
 f.write('  | _,_,_ => []\n\ndef npGenBadRight (i j k:Fin 9):Fin 4→Fin 6→List ℤ:=match i.val,j.val,k.val with\n')
 for ijk,d,N in D:f.write('  | '+', '.join(map(str,ijk))+' => '+mat(N)+'\n')
 f.write('  | _,_,_ => fun _ _=>[]\n\ndef npGenBadLeft (i j k:Fin 9)(a:Fin 6)(c:Fin 4):List ℤ:=npGenTriplePoly i j k a ⟨c.val,by omega⟩\nend PureMulti\n')
print(len(G),len(D),'max coeff sizes',max(len(lst(z)) for _,d,N in G for z in N),'bad denom',[d for _,d,_ in D])
