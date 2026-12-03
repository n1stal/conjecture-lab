module
public import QuantumComplex
@[expose] public section
namespace HLSmells
open scoped BigOperators
noncomputable section
/-- A finite tensor-product pure state, arbitrary finite local dimensions, and
local projective measurements. Each measurement is given by an orthonormal
basis, with arbitrary grouping of its rank-one projectors into the four reported
outcomes. Normalized probabilities are included as usual for a behavior. -/
def finiteQuantum (p:Behavior):Prop:=normalized p ∧
  ∃ m n:ℕ, ∃ psi:Fin m→Fin n→ℂ,
  ∃ A:I→Fin m→Fin m→ℂ,∃ B:I→Fin n→Fin n→ℂ,
  ∃ La:I→Fin m→O,∃ Lb:I→Fin n→O,
  (∑s,∑t,Complex.normSq (psi s t))=1 ∧
  (∀i a b, (∑s,star (A i a s) * A i b s) = if a=b then 1 else 0) ∧
  (∀j a b, (∑t,star (B j a t) * B j b t) = if a=b then 1 else 0) ∧
  (∀i j c d,p i j c d=∑a,∑b, if La i a=c ∧ Lb j b=d then
      Complex.normSq (∑s,∑t,psi s t*star (A i a s)*star (B j b t)) else 0)
theorem pstar_finite_quantum:finiteQuantum pstar:=by
  rcases pstar_quantum with ⟨psi,A,B,h1,h2,h3,h4⟩
  refine ⟨pstar_NS.1,4,4,psi,A,B,(fun _ c=>c),(fun _ d=>d),h1,h2,h3,?_⟩
  intro i j c d
  rw [h4]
  unfold cborn
  symm
  rw [Finset.sum_eq_single c]
  · simp
  · intro a _ hne;simp [hne]
  · simp
#print axioms pstar_finite_quantum
end
end HLSmells
