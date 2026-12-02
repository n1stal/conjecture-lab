module
public import DetModel
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
@[expose] public section
noncomputable section
open Set Submodule BigOperators
namespace DeterminantalKneser
variable {K G I : Type*} [Field K] [AddCommGroup G] [Fintype G] [DecidableEq G]
variable [Fintype I] [DecidableEq I]

/-- A multiplicative character basis of a coordinate algebra. -/
def FourierBasis (b : Module.Basis G K (I→K)) : Prop :=
  b 0 = 1 ∧ ∀ g h, b (g+h) = b g * b h

def baseSpace (b : Module.Basis G K (I→K)) (S : Finset G) : Submodule K (I→K) :=
  span K (b '' (↑S : Set G))

/-- Aperiodicity is expressed by the absence of a nonzero inclusion translate. -/
def Aperiodic (S : Finset G) : Prop :=
  ∀ g : G, (∀ s ∈ S, g+s ∈ S) → g=0

omit [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] in
theorem basisValue_ne_zero (b : Module.Basis G K (I→K)) (hb : FourierBasis b)
    (g : G) (i : I) : b g i ≠ 0 := by
  have H := congrFun (hb.2 g (-g)) i
  rw [add_neg_cancel,hb.1] at H
  change 1 = b g i * b (-g) i at H
  intro h
  rw [h,zero_mul] at H
  exact one_ne_zero H

omit [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] in
theorem baseSpace_dim (b : Module.Basis G K (I→K)) (S : Finset G) :
    Module.finrank K (baseSpace b S) = S.card := by
  classical
  let f : (↑S : Set G) → (I→K) := fun g => b g
  have hi : LinearIndependent K f := b.linearIndependent.comp _ Subtype.val_injective
  have he : Set.range f = b '' (↑S : Set G) := by aesop
  rw [baseSpace,←he,←Set.finrank,←linearIndependent_iff_card_eq_finrank_span.mp hi]
  simp

/-- No nontrivial coordinate clipping preserves the Fourier span of an aperiodic set. -/
theorem fourier_noClip (b : Module.Basis G K (I→K)) (hb : FourierBasis b)
    (S : Finset G) (hS : Aperiodic S) :
    NoClip (baseSpace b S) := by
  classical
  intro A ha hbA
  by_contra! H
  let e : I→K := clip A (1:I→K)
  let a : G→K := fun g => b.repr e g
  have he : ∑ g, a g • b g = e := b.sum_repr e
  have hshift : ∀ s ∈ S, clip A (b s) = ∑ g, a g • b (g+s) := by
    intro s _
    ext i
    have he' := congrFun he i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he'
    calc
      clip A (b s) i = e i * b s i := by
        by_cases hi : i ∈ A <;> simp [e,clip,hi]
      _ = (∑ g, a g * b g i) * b s i := by rw [he']
      _ = ∑ g, a g * b (g+s) i := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro g _
        rw [hb.2]
        simp
        ring
      _ = (∑ g, a g • b (g+s)) i := by simp
  have hsupport : ∀ g, a g ≠ 0 → g = 0 := by
    intro g hg
    apply hS g
    intro s hs
    have hmem : b s ∈ baseSpace b S := subset_span ⟨s,hs,rfl⟩
    have hcl := H (b s) hmem
    rw [baseSpace,Module.Basis.mem_span_image] at hcl
    have hh : b.repr (clip A (b s)) (g+s) = a g := by
      rw [hshift s hs,map_sum]
      simp only [Finsupp.coe_finsetSum,Finset.sum_apply]
      simp only [map_smul,Finsupp.smul_apply,smul_eq_mul,Module.Basis.repr_self_apply,
        add_right_cancel_iff,mul_ite,mul_one,mul_zero]
      simp
    apply hcl
    exact Finsupp.mem_support_iff.mpr (by rw [hh]; exact hg)
  have hconst : e = a 0 • b 0 := by
    rw [←he]
    apply Finset.sum_eq_single 0
    · intro g _ hg
      have hz : a g = 0 := by by_contra h; exact hg (hsupport g h)
      rw [hz,zero_smul]
    · simp
  obtain ⟨i,hi⟩ := ha
  have hex : ∃ j, j ∉ A := by
    by_contra! h
    exact hbA (Finset.eq_univ_of_forall h)
  obtain ⟨j,hj⟩ := hex
  have h1 := congrFun hconst i
  have h0 := congrFun hconst j
  rw [hb.1] at h1 h0
  simp [e,hi] at h1
  simp [e,hj] at h0
  exact one_ne_zero (h1.trans h0.symm)

end DeterminantalKneser
