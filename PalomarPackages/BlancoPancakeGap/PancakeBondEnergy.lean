module

public import PancakeFibres
public import Mathlib.Data.Fintype.Powerset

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
open scoped BigOperators ComplexConjugate
open Finset Complex
noncomputable section
variable {n m : ℕ}

def deckEquivProd : Deck m n ≃ Equiv.Perm (Fin n) × (Fin n → ZMod m) where
  toFun g := (g.pos,g.color)
  invFun p := ⟨p.1,p.2⟩
  left_inv g := by cases g; rfl
  right_inv p := by cases p; rfl

instance [NeZero m] : Fintype (Deck m n) :=
  Fintype.ofEquiv _ (deckEquivProd (m:=m) (n:=n)).symm

def allNorm (f : Deck 2 n → ℂ) : ℝ := ∑ g, Complex.normSq (f g)

def allMean (f : Deck 2 n → ℂ) : ℂ := ∑ g, f g

def burntEdge (f : Deck 2 n → ℂ) (g : Deck 2 n) (k : Fin n) : ℝ :=
  Complex.normSq (f g-f (g.flip k 1))/2

def burntEnergy (f : Deck 2 n → ℂ) : ℝ := ∑ g, ∑ k : Fin n, burntEdge f g k

def fiberNorm (B : Bond (n+1)) (f : Deck 2 (n+1) → ℂ) : ℝ :=
  ∑ g : BondFiber B, Complex.normSq (f g.1)

def fiberMean (B : Bond (n+1)) (f : Deck 2 (n+1) → ℂ) : ℂ :=
  ∑ g : BondFiber B, f g.1

def fiberEnergy (B : Bond (n+1)) (f : Deck 2 (n+1) → ℂ) : ℝ :=
  ∑ g : BondFiber B, ∑ k : Fin n, Complex.normSq (f g.1-f (fiberFlip B g k).1)/2

theorem fiber_bound (B : Bond (n+1)) (f : Deck 2 (n+1) → ℂ) (t : ℝ)
    (hsmall : ∀ u : Deck 2 n → ℂ, allMean u=0 → t*allNorm u ≤ burntEnergy u)
    (hm : fiberMean B f=0) : t*fiberNorm B f ≤ fiberEnergy B f := by
  classical
  by_cases hB : Nonempty (BondFiber B)
  · obtain ⟨e,he⟩ := bondFiber_graphEquiv B hB
    let u : Deck 2 n → ℂ := fun h => f (e.symm h).1
    have hm' : allMean u=fiberMean B f := by
      unfold allMean fiberMean u
      exact (Fintype.sum_equiv e _ _ (by intro g; simp)).symm
    have hn : allNorm u=fiberNorm B f := by
      unfold allNorm fiberNorm u
      exact (Fintype.sum_equiv e _ _ (by intro g; simp)).symm
    have hE : burntEnergy u=fiberEnergy B f := by
      unfold burntEnergy fiberEnergy
      exact (Fintype.sum_equiv e _ _ (by
        intro g
        apply sum_congr rfl
        intro k hk
        unfold burntEdge u
        rw [e.symm_apply_apply,←he g k,e.symm_apply_apply])).symm
    have hh := hsmall u (hm'.trans hm)
    rwa [hn,hE] at hh
  · haveI : IsEmpty (BondFiber B) := not_nonempty_iff.mp hB
    simp [fiberNorm,fiberEnergy]

theorem fiberNorm_filter (B : Bond (n+1)) (f : Deck 2 (n+1) → ℂ) :
    fiberNorm B f = ∑ g, if B∈bondSet g then Complex.normSq (f g) else 0 := by
  classical
  unfold fiberNorm
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (p:=fun g : Deck 2 (n+1) => B∈bondSet g)
    (Finset.univ.filter (fun g : Deck 2 (n+1) => B∈bondSet g))
    (by intro g; simp) (fun g => Complex.normSq (f g))).symm

theorem sum_fiberNorm (f : Deck 2 (n+1) → ℂ) :
    ∑ B : Bond (n+1), fiberNorm B f = (n+1:ℝ)*allNorm f := by
  classical
  simp_rw [fiberNorm_filter]
  rw [sum_comm]
  unfold allNorm
  rw [mul_sum]
  apply sum_congr rfl
  intro g hg
  rw [←sum_filter]
  have h : (Finset.univ.filter (fun B : Bond (n+1) => B∈bondSet g))=bondSet g := by ext B; simp
  rw [h,sum_const,card_bondSet,nsmul_eq_mul]
  norm_cast


theorem allowed_iff_neCut (B : Bond (n+1)) (g : BondFiber B) (k : Fin (n+1)) :
    B∈allowedSet g.1 k ↔ k≠fiberCut B g := by
  constructor
  · intro h hk
    rcases mem_image.mp h with ⟨p,hp,hpB⟩
    have hp' := (mem_erase.mp hp).1
    have he := (bondAt_injective g.1) (hpB.trans (fiberCut_spec B g).symm)
    exact hp' (he.trans hk.symm)
  · exact allowed_of_neCut B g k

theorem fiberEnergy_inner (B : Bond (n+1)) (f : Deck 2 (n+1) → ℂ)
    (g : BondFiber B) :
    (∑ k : Fin n, Complex.normSq (f g.1-f (fiberFlip B g k).1)/2) =
      ∑ j : Fin (n+1), if B∈allowedSet g.1 j then burntEdge f g.1 j else 0 := by
  classical
  rw [←sum_filter]
  apply sum_bij (fun k hk => skip (fiberCut B g) k)
  · intro k hk
    simp only [mem_filter,mem_univ,true_and]
    exact (allowed_iff_neCut B g _).mpr (skip_ne _ _)
  · intro k₁ h₁ k₂ h₂ he
    exact skip_injective _ he
  · intro j hj
    have hn := (allowed_iff_neCut B g j).mp (mem_filter.mp hj).2
    exact ⟨unskip (fiberCut B g) j hn,mem_univ _,skip_unskip _ _ _⟩
  · intro k hk
    rfl

theorem fiberEnergy_filter (B : Bond (n+1)) (f : Deck 2 (n+1) → ℂ) :
    fiberEnergy B f = ∑ g : Deck 2 (n+1), ∑ k : Fin (n+1),
      if B∈allowedSet g k then burntEdge f g k else 0 := by
  classical
  unfold fiberEnergy
  simp_rw [fiberEnergy_inner B f]
  let F : Deck 2 (n+1) → ℝ := fun g =>
    ∑ k : Fin (n+1), if B∈allowedSet g k then burntEdge f g k else 0
  have hsub : (∑ g : BondFiber B, F g.1) =
      ∑ g : Deck 2 (n+1), if B∈bondSet g then F g else 0 := by
    rw [←sum_filter]
    exact (Finset.sum_subtype (p:=fun g : Deck 2 (n+1) => B∈bondSet g)
      (Finset.univ.filter (fun g : Deck 2 (n+1) => B∈bondSet g))
      (by intro g; simp) F).symm
  change (∑ g : BondFiber B, F g.1) = ∑ g, F g
  rw [hsub]
  apply sum_congr rfl
  intro g hg
  by_cases hB : B∈bondSet g
  · simp [hB]
  · rw [ite_eq_right hB]
    unfold F
    symm
    apply sum_eq_zero
    intro k hk
    exact ite_eq_right (fun he => hB (allowed_subset g k he))

theorem sum_fiberEnergy (f : Deck 2 (n+1) → ℂ) :
    ∑ B : Bond (n+1), fiberEnergy B f = (n:ℝ)*burntEnergy f := by
  classical
  simp_rw [fiberEnergy_filter]
  rw [sum_comm]
  unfold burntEnergy
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro g hg
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [←sum_filter]
  have h : Finset.univ.filter (fun B : Bond (n+1) => B∈allowedSet g k)=allowedSet g k := by
    ext B
    simp
  rw [h,sum_const,card_allowedSet,nsmul_eq_mul]
  simp

/-- Exact all-bond amplification of the smaller signed pancake gap, for
functions orthogonal to every actual signed-bond indicator. -/
theorem all_bond_amplification (f : Deck 2 (n+1) → ℂ) (t : ℝ)
    (hsmall : ∀ u : Deck 2 n → ℂ, allMean u=0 → t*allNorm u ≤ burntEnergy u)
    (hmean : ∀ B : Bond (n+1), fiberMean B f=0) :
    t*(n+1:ℝ)*allNorm f ≤ (n:ℝ)*burntEnergy f := by
  have hh : (∑ B : Bond (n+1), t*fiberNorm B f) ≤ ∑ B, fiberEnergy B f :=
    sum_le_sum (fun B _ => fiber_bound B f t hsmall (hmean B))
  rw [←mul_sum,sum_fiberNorm,sum_fiberEnergy] at hh
  rwa [mul_assoc]


theorem burnt_involutive (k : Fin n) : Function.Involutive (Deck.flip (m:=2) k 1) := by
  intro g
  have h : -(1:ZMod 2)=1 := by decide
  simpa only [h] using Deck.flip_flip_neg k (1:ZMod 2) g

def burntFlipEquiv (k : Fin n) : Deck 2 n ≃ Deck 2 n :=
  (burnt_involutive k).toPerm _

theorem sum_deck_prod [NeZero m] {R : Type*} [AddCommMonoid R] (f : Deck m n → R) :
    ∑ g, f g = ∑ p : Equiv.Perm (Fin n), ∑ c : Fin n → ZMod m, f ⟨p,c⟩ := by
  calc
    _ = ∑ z : Equiv.Perm (Fin n) × (Fin n → ZMod m), f (deckEquivProd.symm z) :=
      Fintype.sum_equiv deckEquivProd _ _ (by intro g; cases g; rfl)
    _ = _ := Fintype.sum_prod_type _

theorem deckNorm_eq_allNorm (f : Deck 2 n → ℂ) : deckNorm f=allNorm f := by
  unfold deckNorm deckInner allNorm
  rw [sum_deck_prod]
  simp only [Complex.re_sum]
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro c hc
  simp [Complex.normSq_apply,Complex.mul_re]

theorem deckMean_eq_allMean (f : Deck 2 n → ℂ) : deckMean f=allMean f := by
  rw [allMean,sum_deck_prod]
  rfl

def locEnergy (f : Deck 2 n → ℂ) (g : Deck 2 n) (k : Fin n) : ℝ :=
  (conj (f g)*(f g-f (g.flip k 1))).re

theorem burntEdge_eq_sym (f : Deck 2 n → ℂ) (g : Deck 2 n) (k : Fin n) :
    burntEdge f g k=(locEnergy f g k+locEnergy f (g.flip k 1) k)/2 := by
  unfold burntEdge locEnergy
  rw [burnt_involutive k g]
  simp only [Complex.normSq_apply,Complex.mul_re,Complex.sub_re,Complex.sub_im,
    Complex.conj_re,Complex.conj_im]
  ring

theorem burntEnergy_eq_local (f : Deck 2 n → ℂ) :
    burntEnergy f=∑ g,∑ k : Fin n, locEnergy f g k := by
  unfold burntEnergy
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  simp_rw [burntEdge_eq_sym,add_div,sum_add_distrib,div_eq_mul_inv,←sum_mul]
  have h : (∑ g : Deck 2 n, locEnergy f (g.flip k 1) k)=∑ g, locEnergy f g k := by
    exact (burntFlipEquiv k).sum_comp (fun g => locEnergy f g k)
  rw [h]
  ring

theorem burntEnergy_eq_deckEnergy (f : Deck 2 n → ℂ) :
    burntEnergy f=deckEnergy f := by
  rw [burntEnergy_eq_local]
  unfold deckEnergy deckInner lap
  rw [sum_deck_prod]
  have h : -(1:ZMod 2)=1 := by decide
  simp only [h,mul_sum,locEnergy,Complex.re_sum]
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro c hc
  apply sum_congr rfl
  intro k hk
  congr 1
  ring

theorem all_bond_amplification_deck (f : Deck 2 (n+1) → ℂ) (t : ℝ)
    (hsmall : ∀ u : Deck 2 n → ℂ, deckMean u=0 → t*deckNorm u ≤ deckEnergy u)
    (hmean : ∀ B : Bond (n+1), fiberMean B f=0) :
    t*(n+1:ℝ)*deckNorm f ≤ (n:ℝ)*deckEnergy f := by
  rw [deckNorm_eq_allNorm,←burntEnergy_eq_deckEnergy]
  apply all_bond_amplification f t _ hmean
  intro u hu
  rw [←deckNorm_eq_allNorm,burntEnergy_eq_deckEnergy]
  apply hsmall
  rwa [deckMean_eq_allMean]

end
end Pancake
