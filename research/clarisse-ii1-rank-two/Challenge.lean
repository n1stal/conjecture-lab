module
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order

@[expose] public section
open Matrix Finset Complex
open scoped ComplexOrder ComplexConjugate BigOperators
namespace PPTBoundary
noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J]
def dyad (u v : J→ℂ) : Matrix J J ℂ := vecMulVec u (star v)
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
def prodVec (x:A→ℂ) (y:B→ℂ) : A×B→ℂ := fun p=>x p.1*y p.2
def purity {K : Type*} [Fintype K] (X : Matrix K K ℂ) := (X*X).trace.re
end
end PPTBoundary
namespace QubitCollar
noncomputable section
variable {K:Type*} [Fintype K] [DecidableEq K]
def eFrob (X:Matrix K K ℂ):ℝ:=∑i,∑j,‖X i j‖^2
end
end QubitCollar
open PPTBoundary QubitCollar
namespace SchmidtTwo
noncomputable section
variable {A B K:Type*}[Fintype A][Fintype B][Fintype K][DecidableEq A][DecidableEq B][DecidableEq K]
abbrev Mat(A B:Type*):=Matrix (A×B) (A×B) ℂ
def rankK(k:ℕ)(z:A×B→ℂ):Prop:=
  ∃a:Fin k→A→ℂ,∃b:Fin k→B→ℂ,z=∑i,prodVec (a i) (b i)
end
end SchmidtTwo
open SchmidtTwo
namespace SchmidtK
noncomputable section
variable {A B : Type*}[Fintype A][Fintype B][DecidableEq A][DecidableEq B]
def schmidtK (k:ℕ)(X:Mat A B):Prop:=
  ∃ N:ℕ,∃w:Fin N→ℝ,∃z:Fin N→A×B→ℂ,
    (∀i,0≤w i)∧(∀i,rankK k (z i))∧X=∑i,w i •dyad (z i) (z i)
end
end SchmidtK

namespace HildebrandPhysical
noncomputable section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
/-- Transpose only the first physical factor, in the product basis. -/
def pt (X : Matrix (ι × κ) (ι × κ) ℂ) :
    Matrix (ι × κ) (ι × κ) ℂ := fun p q => X (q.1,p.2) (p.1,q.2)
end
end HildebrandPhysical

namespace PPTBoundary
noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J]
def ses (H : Matrix J J ℂ) (x y : J→ℂ) : ℂ := star x ⬝ᵥ (H *ᵥ y)
end
end PPTBoundary

namespace SchmidtTwo
noncomputable section
variable {K A B:Type*}[Fintype K][Fintype A][Fintype B][DecidableEq K][DecidableEq A][DecidableEq B]
def mass (x:K→ℂ):ℝ:=∑i,normSq (x i)
end
end SchmidtTwo

open PPTBoundary QubitCollar SchmidtTwo SchmidtK
namespace ClarisseK2
noncomputable section
variable {A B:Type*}[Fintype A][Fintype B][DecidableEq A][DecidableEq B]

/-- The entire k=2 case of Clarisse (2005) Conjecture II.1, for
arbitrary finite complex bipartite systems and mixed density states. -/
theorem clarisse_schmidt_two_white_noise (rho:Mat A B)(hr:rho.PosSemidef)(ht:rho.trace=1)
    (beta:ℝ)(hlo:-1≤beta)(hhi:beta≤14):
    schmidtK 2 ((1:Mat A B)+beta •rho):=by sorry

/-- The dimension-free endpoint 14 is optimal, with an actual PSD
trace-one state on a 4-by-4 system as witness. -/
theorem clarisse_sharpness:
    ∃rho:Mat (Fin 4) (Fin 4),rho.PosSemidef∧rho.trace=1∧
      ∀beta:ℝ,14<beta→¬schmidtK 2 ((1:Mat (Fin 4) (Fin 4))+beta •rho):=by sorry

/-- A strictly low partial-transpose eigenvalue forces negativity on
a Schmidt-rank-at-most-two vector (one-copy distillability). -/
theorem one_copy_distillability_strict (rho:Mat A B)(hr:rho.PosSemidef)(ht:rho.trace=1)
    (u:A×B→ℂ)(hu:mass u=1)(lambda:ℝ)(hl:lambda< -(1/14:ℝ))
    (he:HildebrandPhysical.pt rho*ᵥu=(lambda:ℂ) •u):
    ∃z:A×B→ℂ,rankK 2 z∧(ses (HildebrandPhysical.pt rho) z z).re<0:=by sorry

/-- Equality at -1/14 does not suffice for that one-copy conclusion;
this is not a statement about multiple-copy distillability. -/
theorem one_copy_equality_counterexample:
    ∃rho:Mat (Fin 4) (Fin 4),rho.PosSemidef∧rho.trace=1∧
      ∃u:Fin 4×Fin 4→ℂ,mass u=1∧HildebrandPhysical.pt rho*ᵥu=(-1/14:ℂ) •u∧
        ∀z:Fin 4×Fin 4→ℂ,rankK 2 z→0≤(ses (HildebrandPhysical.pt rho) z z).re:=by sorry

/-- Absolute spectral threshold sufficient for Schmidt number at most
two, using actual Hermitian eigenvalues and every global unitary. -/
theorem absolute_SN2_of_spectral_threshold (rho:Mat A B)(hr:rho.PosSemidef)(ht:rho.trace=1)
    (t:ℝ)(hcond:1≤((Fintype.card (A×B):ℝ)+14)*t-
      15*∑i,max (t-hr.isHermitian.eigenvalues i) 0):
    ∀U:unitary (Mat A B),schmidtK 2 ((U:Mat A B)*rho*(U:Mat A B)ᴴ):=by sorry

/-- Both exact spectral conditions of ABMS 2026 Conjecture 1 at chi=2.
The ascending eigenvalues reverse Mathlib's canonical decreasing
order. For D>0 the cut index (D+13)/15 equals ceil((D-1)/15). -/
theorem abms_conjecture_one_chi_two (rho:Mat A B)(hr:rho.PosSemidef)(ht:rho.trace=1)
    (h:
      let d:=Fintype.card (A×B)
      let l:=fun i:Fin d=>hr.isHermitian.eigenvalues₀ i.rev
      (∀i:Fin d,((d:ℝ)+14)⁻¹≤l i) ∨
      ∃c:Fin d,c.val=(d+13)/15∧
        1≤15*(∑i∈Iio c,l i)+((d:ℝ)-15*(c.val:ℝ)+14)*l c):
    ∀U:unitary (Mat A B),schmidtK 2 ((U:Mat A B)*rho*(U:Mat A B)ᴴ):=by sorry

end

noncomputable section
variable {A:Type*}[Fintype A][DecidableEq A]
variable {B:Type*}[Fintype B][DecidableEq B]

/-- The sharp coefficient is attained in every pair of local
dimensions at least four, via a genuine density state. -/
theorem clarisse_sharpness_each_dim (hA:4≤Fintype.card A)(hB:4≤Fintype.card B):
    ∃rho:Mat A B,rho.PosSemidef∧rho.trace=1∧
      ∀beta:ℝ,14<beta→¬schmidtK 2 ((1:Mat A B)+beta •rho):=by sorry
end
end ClarisseK2
