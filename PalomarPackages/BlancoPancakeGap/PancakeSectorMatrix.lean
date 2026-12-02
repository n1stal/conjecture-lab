module

public import PancakeBondProjection
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

-- These seven options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

namespace Pancake
open scoped BigOperators ComplexConjugate Matrix ComplexOrder
open Finset Complex Matrix
noncomputable section
variable {n m : ℕ} [NeZero m]

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def posFlip (k : Fin n) (p : Perm n) : Perm n := p.trans (reversePerm k)

@[simp] theorem posFlip_apply (k : Fin n) (p : Perm n) (i : Fin n) :
    posFlip k p i=reverseAt k (p i) := rfl

theorem posFlip_involutive (k : Fin n) : Function.Involutive (posFlip k) := by
  intro p
  ext i
  simp only [posFlip_apply]
  exact congrArg Fin.val (reverseAt_involutive k (p i))

theorem chargeSum_posFlip (r : Fin n→ZMod m) (p : Perm n) (k : Fin n) :
    chargeSum r (posFlip k p) k=chargeSum r p k := by
  unfold chargeSum
  apply sum_congr rfl
  intro i hi
  rw [posFlip_apply]
  by_cases h : (p i).val≤k.val
  · rw [ite_eq_left ((reverseAt_touched k _).mpr h),ite_eq_left h]
  · rw [ite_eq_right (fun he=>h ((reverseAt_touched k _).mp he)),ite_eq_right h]

def sectorMatrix (r : Fin n→ZMod m) : Matrix (Perm n) (Perm n) ℂ :=
  fun p q => ∑ k : Fin n, ((if p=q then 1 else 0) -
    if q=posFlip k p then ((root (chargeSum r p k)).re:ℂ) else 0)

theorem sectorMatrix_mulVec (r : Fin n→ZMod m) (u : Perm n→ℂ) :
    sectorMatrix r *ᵥ u = sectorLap r u := by
  classical
  funext p
  unfold Matrix.mulVec dotProduct sectorMatrix sectorLap
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  simp_rw [sub_mul,sum_sub_distrib,ite_mul,zero_mul,sum_ite_eq, sum_ite_eq',mem_univ,ite_true,one_mul]
  rfl

theorem sectorMatrix_hermitian (r : Fin n→ZMod m) : (sectorMatrix r).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro p q
  unfold sectorMatrix
  change conj (∑ k:Fin n, ((if q=p then 1 else 0)-if p=posFlip k q then ((root (chargeSum r q k)).re:ℂ) else 0)) = _
  rw [map_sum]
  apply sum_congr rfl
  intro k hk
  have he : p=posFlip k q ↔ q=posFlip k p := by
    constructor
    · intro h
      rw [h,posFlip_involutive k q]
    · intro h
      rw [h,posFlip_involutive k p]
  by_cases hqp : q=posFlip k p
  · subst q
    have hp : p=posFlip k (posFlip k p) := (posFlip_involutive k p).symm
    rw [ite_eq_left hp,ite_eq_left rfl,chargeSum_posFlip]
    by_cases h : p=posFlip k p
    · rw [ite_eq_left h,ite_eq_left h.symm]
      simp
    · rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
      simp
  · rw [ite_eq_right hqp,ite_eq_right (fun hp=>hqp (he.mp hp))]
    by_cases h : p=q
    · subst q
      simp
    · rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
      simp

theorem sectorInner_symm (r : Fin n→ZMod m) (u v : Perm n→ℂ) :
    posInner (sectorLap r u) v=posInner u (sectorLap r v) := by
  rw [←sectorMatrix_mulVec,←sectorMatrix_mulVec]
  unfold posInner Matrix.mulVec dotProduct
  simp_rw [map_sum,map_mul,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro q hq
  have h : conj (sectorMatrix r q p)=sectorMatrix r p q := (sectorMatrix_hermitian r).apply p q
  rw [h]
  ring

theorem posNorm_eq_normSq (u : Perm n→ℂ) :
    posNorm u=∑ p,Complex.normSq (u p) := by
  unfold posNorm posInner
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro p hp
  simp [Complex.normSq_apply,Complex.mul_re]

theorem posNorm_pos {u : Perm n→ℂ} (hu:u≠0) : 0<posNorm u := by
  rw [posNorm_eq_normSq]
  obtain ⟨p,hp⟩ : ∃ p,u p≠0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  exact sum_pos' (fun q _=>Complex.normSq_nonneg _) ⟨p,mem_univ p,Complex.normSq_pos.mpr hp⟩

theorem posEnergy_eigen (r : Fin n→ZMod m) (u : Perm n→ℂ) (lam:ℝ)
    (he : sectorLap r u = fun p=>(lam:ℂ)*u p) :
    posEnergy r u=lam*posNorm u := by
  unfold posEnergy posNorm posInner
  rw [he]
  have h : (∑p,conj (u p)*((lam:ℂ)*u p)) = (lam:ℂ)*∑p,conj (u p)*u p := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p hp
    ring
  rw [h,Complex.mul_re]
  simp

theorem sector_bound_of_eigen (r : Fin n→ZMod m) (t:ℝ)
    (he : ∀ (lam:ℝ) (u:Perm n→ℂ), u≠0 →
      sectorLap r u=(fun p=>(lam:ℂ)*u p) → t≤lam) :
    ∀ u:Perm n→ℂ, t*posNorm u≤posEnergy r u := by
  classical
  let A := sectorMatrix r
  let B : Matrix (Perm n) (Perm n) ℂ := A-(t:ℂ)•1
  have hA : A.IsHermitian := sectorMatrix_hermitian r
  have ht : IsSelfAdjoint (t:ℂ) := by change conj (t:ℂ)=(t:ℂ); simp
  have hB : B.IsHermitian := hA.sub (Matrix.isHermitian_one.smul ht)
  have hb : B.PosSemidef := by
    rw [hB.posSemidef_iff_eigenvalues_nonneg]
    intro j
    change 0 ≤ hB.eigenvalues j
    let v : Perm n→ℂ := ⇑(hB.eigenvectorBasis j)
    have hvne : v≠0 := by
      intro h
      have hv : hB.eigenvectorBasis j=0 := by ext p; exact congrFun h p
      have hn := (hB.eigenvectorBasis.orthonormal.norm_eq_one j)
      rw [hv,norm_zero] at hn
      norm_num at hn
    have hev := hB.mulVec_eigenvectorBasis j
    change B *ᵥ v=(hB.eigenvalues j)•v at hev
    have hv : sectorLap r v = fun p=>((hB.eigenvalues j+t:ℝ):ℂ)*v p := by
      funext p
      have hp := congrFun hev p
      change (A-(t:ℂ)•1)*ᵥv = _ at hev
      rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec] at hev
      have hp' := congrFun hev p
      change (sectorMatrix r *ᵥ v) p - (t:ℂ)*v p = ((hB.eigenvalues j:ℝ):ℂ)*v p at hp'
      rw [sectorMatrix_mulVec] at hp'
      push_cast
      linear_combination hp'
    have hh := he (hB.eigenvalues j+t) v hvne hv
    linarith
  intro u
  have hh := hb.re_dotProduct_nonneg u
  change 0 ≤ (star u ⬝ᵥ (B *ᵥ u)).re at hh
  unfold B at hh
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec] at hh
  change 0 ≤ (∑ p,conj (u p)*((A*ᵥu) p-(t:ℂ)*u p)).re at hh
  change t*(posInner u u).re ≤ (posInner u (sectorLap r u)).re
  unfold posInner
  change 0 ≤ (∑ p,conj (u p)*((sectorMatrix r *ᵥ u) p-(t:ℂ)*u p)).re at hh
  rw [sectorMatrix_mulVec] at hh
  simp_rw [mul_sub,sum_sub_distrib,Complex.sub_re] at hh
  have hm : (∑ p,conj (u p)*((t:ℂ)*u p)) = (t:ℂ)*∑ p,conj (u p)*u p := by
    rw [mul_sum]
    apply sum_congr rfl
    intros
    ring
  rw [hm,Complex.mul_re] at hh
  simp at hh
  simpa [Complex.re_sum,Complex.mul_re] using hh

end
end Pancake
