from fractions import Fraction as F
from itertools import permutations
from math import lcm,gcd
from pathlib import Path
out=Path.cwd()
def arr(xs):
 return "#["+ ",".join(map(str,xs))+"]"
def nested(xs):
 return "#[\n  "+",\n  ".join(arr(x) for x in xs)+"]"
head="""import SignedFiniteBase
namespace Pancake
open scoped BigOperators Matrix ComplexConjugate ComplexOrder
open Finset Complex Matrix
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
"""
tables=head
for n in range(2,6):
 P=list(permutations(range(n)));ix={p:i for i,p in enumerate(P)};N=len(P)
 tab=[[p.index(i) for i in range(n)] for p in P]
 tables+=f"""
def signedTable{n}Data : Array (Array ℕ) := {nested(tab)}
def signedTable{n} (i:Fin {N}) (j:Fin {n}) : Fin {n} :=
  Fin.ofNat {n} ((signedTable{n}Data[i.val]!).getD j.val 0)
theorem signedTable{n}_bijective : ∀i, Function.Bijective (signedTable{n} i) := by
  intro i
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  have h : ∀i : Fin {N}, ∀ a b : Fin {n}, signedTable{n} i a = signedTable{n} i b → a=b := by decide +kernel
  exact h i
theorem signedTable{n}_injective : Function.Injective signedTable{n} := by
  have h : ∀i j : Fin {N}, (∀a:Fin {n},signedTable{n} i a=signedTable{n} j a) → i=j := by decide +kernel
  intro i j he
  exact h i j (fun a=>congrFun he a)
"""
 for q in range(2,n+1):
  A=[[int(i==j)*(n-1) for j in range(N)] for i in range(N)]
  for i,p in enumerate(P):
   for k in range(1,n+1):
    A[i][ix[p[:k][::-1]+p[k:]]]-=(-1)**sum(x<q for x in p[:k])
  Orig=A
  A=[list(map(F,row)) for row in A]; rows=[]; weights=[]
  for k in range(N):
   p=A[k][k]
   if not p:
    assert all(A[k][i]==0 for i in range(k,N));continue
   assert p>0
   r=A[k][k:];D=lcm(*(x.denominator for x in r));vv=[int(x*D) for x in r];G=gcd(*vv);v=[0]*k+[x//G for x in vv]
   weights.append(F(G,D)**2/p);rows.append(v)
   for i in range(k+1,N):
    if A[i][k]==0:continue
    for j in range(i,N):
     if A[k][j]:A[i][j]-=A[i][k]*A[k][j]/p;A[j][i]=A[i][j]
  W=lcm(*(x.denominator for x in weights));wi=[int(x*W) for x in weights];K=len(rows)
  # Data in columns to cheaply retrieve columns in dot products
  data=f"""import SignedTables
namespace Pancake
open scoped BigOperators Matrix ComplexConjugate ComplexOrder
open Finset Complex Matrix
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def signedD{n}Q{q} : ℤ := {W}
def signedW{n}Q{q}Data : Array ℤ := {arr(wi)}
def signedG{n}Q{q}Data : Array (Array ℤ) := {nested(list(zip(*rows)))}
def signedW{n}Q{q} (k:Fin {K}) : ℤ := signedW{n}Q{q}Data.getD k.val 0
def signedG{n}Q{q} (k:Fin {K}) (i:Fin {N}) : ℤ := (signedG{n}Q{q}Data[i.val]!).getD k.val 0

theorem signedD{n}Q{q}_pos : 0<signedD{n}Q{q} := by decide +kernel
theorem signedW{n}Q{q}_nonneg : ∀k,0≤signedW{n}Q{q} k := by decide +kernel
end Pancake
"""
  (out/f"SignedData{n}Q{q}.lean").write_text(data)
  check=f"""import SignedData{n}Q{q}
namespace Pancake
open scoped BigOperators Matrix
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def signedCheck{n}Q{q} (i:Fin {N}) : Prop :=
  ∀ j:Fin {N}, signedD{n}Q{q} * signedIntMatrix signedTable{n} {q} i j =
    intGram signedW{n}Q{q} signedG{n}Q{q} i j
instance signedCheck{n}Q{q}Dec (i:Fin {N}) : Decidable (signedCheck{n}Q{q} i) := inferInstanceAs (Decidable (∀ j:Fin {N}, signedD{n}Q{q} * signedIntMatrix signedTable{n} {q} i j = intGram signedW{n}Q{q} signedG{n}Q{q} i j))
"""
  # chunks avoid giant kernel theorem.
  chunk=1 if n==5 else (4 if n==4 else N)
  for i in range(0,N,chunk):
   end=min(i+chunk,N)
   check+=f"theorem signedChk{n}Q{q}_{i} : ∀i:Fin {N}, {i} ≤ i.val → i.val < {end} → signedCheck{n}Q{q} i := by decide +kernel\n"
  check+=f"theorem signedPSD{n}Q{q} : (sectorMatrix (canonCharge (n:={n}) {q})-1).PosSemidef := by\n"
  check+=f"  apply signedInt_certificate signedTable{n} signedTable{n}_bijective signedTable{n}_injective (by decide) {q} signedD{n}Q{q} signedD{n}Q{q}_pos signedW{n}Q{q} signedG{n}Q{q} signedW{n}Q{q}_nonneg\n  intro i j\n"
  # combine using omega via simple if
  for i in range(0,N,chunk):
   end=min(i+chunk,N)
   if end<N: check+=f"  by_cases h{i}:i.val<{end}\n  · exact signedChk{n}Q{q}_{i} i (by omega) h{i} j\n"
   else: check+=f"  exact signedChk{n}Q{q}_{i} i (by omega) (by omega) j\n"
  check+="#print axioms signedPSD"+str(n)+"Q"+str(q)+"\nend Pancake\n"
  (out/f"SignedCheck{n}Q{q}.lean").write_text(check)
tables+="end Pancake\n"
(out/"SignedTables.lean").write_text(tables)
