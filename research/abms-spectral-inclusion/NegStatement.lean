module
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexOrder ComplexConjugate Kronecker
namespace AbsoluteNegativity
noncomputable section
variable {A B J : Type*} [Fintype A] [Fintype B] [Fintype J]
  [DecidableEq A] [DecidableEq B] [DecidableEq J]

abbrev Bipartite (A B:Type*):=Matrix (A×B) (A×B) ℂ
/-- Physical partial transpose of the second tensor factor in the chosen
product basis. -/
def partialTranspose (X:Bipartite A B):Bipartite A B:=
  fun p q=>X (p.1,q.2) (q.1,p.2)
/-- Physical partial trace over the second tensor factor. -/
def partialTraceB (X:Bipartite A B):Matrix A A ℂ:=
  fun i j=>∑b:B,X (i,b) (j,b)
/-- The actual k-reduction map id ⊗ RED_k of the source. -/
def reduction (k:ℕ)(X:Bipartite A B):Bipartite A B:=
  (Matrix.of (fun (p q:A×B)=>if p.2=q.2 then partialTraceB X p.1 q.1 else 0)) -
    (1/(k:ℝ)) • X
/-- On a Hermitian matrix the physical trace norm Tr(sqrt(H†H)) is the
sum of absolute values of the real eigenvalues. -/
def hermitianTraceNorm (X:Matrix J J ℂ)(h:X.IsHermitian):ℝ:=
  ∑i,|h.eigenvalues i|
/-- Exact absolute negativity threshold using the trace norm of the partial
transpose after every global unitary. Hermiticity is explicit. -/
def NEGFS (X:Bipartite A B)(gamma:ℝ):Prop:=
  X.PosSemidef ∧ X.trace=1 ∧
  ∀U:unitary (Bipartite A B),∃h:(partialTranspose ((U:Bipartite A B)*X*(U:Bipartite A B)ᴴ)).IsHermitian,
    (hermitianTraceNorm _ h-1)/2≤gamma
/-- Exact positive k-reduction from spectrum, over the same global unitary
orbit, as in Definition 9 of the source. -/
def PREDFS (k:ℕ)(X:Bipartite A B):Prop:=
  X.PosSemidef ∧ X.trace=1 ∧ ∀U:unitary (Bipartite A B),
    (reduction k ((U:Bipartite A B)*X*(U:Bipartite A B)ᴴ)).PosSemidef

def frobSq(X:Matrix J J ℂ):ℝ:=∑i,∑j,‖X i j‖^2
def quadratic (X:Matrix J J ℂ)(v:J→ℂ):ℝ:=(star v ⬝ᵥ (X *ᵥ v)).re

/-- The explicit unit-amplitude correlated vector on the first k+1 indices. -/
def copyVec (k:ℕ)(m n:ℕ):Fin m×Fin n→ℂ:=
  fun p=>if p.1.val=p.2.val ∧ p.1.val≤k then 1 else 0
/-- The product projection excludes precisely the correlated coordinate (k,k)
from the last m-k Alice rows. -/
def noiseDiag (k:ℕ)(m n:ℕ):Fin m×Fin n→ℂ:=
  fun p=>if k≤p.1.val ∧ ¬(p.1.val=k ∧ p.2.val=k) then 1 else 0
def pureProj (k m n:ℕ):Bipartite (Fin m) (Fin n):=
  (1/((k:ℝ)+1)) • vecMulVec (copyVec k m n) (star (copyVec k m n))
def noiseProj(k m n:ℕ):Bipartite (Fin m) (Fin n):=diagonal (noiseDiag k m n)
def raw(k m n:ℕ):Bipartite (Fin m) (Fin n):=pureProj k m n+noiseProj k m n
/-- Explicit density: a uniform mixture of an entangled ray and orthogonal
product basis rays. -/
def state (k m n:ℕ):Bipartite (Fin m) (Fin n):=
  (1/((n:ℝ)*(m-k:ℕ))) • raw k m n

def testAmp(k n:ℕ):ℝ:=1/((n:ℝ)*((k:ℝ)+1))
def testVec(k m n:ℕ):Fin m×Fin n→ℂ:=
  fun p=>if p.1.val=p.2.val ∧ p.1.val≤k then
    if p.1.val=k then (testAmp k n:ℂ) else 1 else 0

end
end AbsoluteNegativity
