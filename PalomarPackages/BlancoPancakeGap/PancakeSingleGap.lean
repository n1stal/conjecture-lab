module

public import PancakeSectorMatrix
public import NaturalShift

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
variable {n m : ℕ} [NeZero m]

theorem posInner_sub_left (u v w : Perm n→ℂ) :
    posInner (fun p=>u p-v p) w=posInner u w-posInner v w := by
  unfold posInner
  simp only [map_sub,sub_mul,sum_sub_distrib]

theorem posInner_real_left (t:ℝ) (u v : Perm n→ℂ) :
    posInner (fun p=>(t:ℂ)*u p) v=(t:ℂ)*posInner u v := by
  unfold posInner
  rw [mul_sum]
  apply sum_congr rfl
  intro p hp
  simp only [map_mul,Complex.conj_ofReal]
  ring

theorem posInner_real_right (t:ℝ) (u v : Perm n→ℂ) :
    posInner u (fun p=>(t:ℂ)*v p)=(t:ℂ)*posInner u v := by
  unfold posInner
  rw [mul_sum]
  apply sum_congr rfl
  intros
  ring

def naturalPull (x:Fin n) (v:Fin n→ℂ) : Perm n→ℂ :=
  fun p=>v (p x).rev

def mixedPull (x y:Fin n) (v:Fin n→ℂ) : Perm n→ℂ :=
  fun p=>mixedVec v (p x) (p y)

theorem naturalPull_intertwine (x:Fin n) (v:Fin n→ℂ) :
    sectorLap (singleCharge x (1:ZMod 2)) (naturalPull x v)=
      naturalPull x (naturalMat (-1) v) := by
  funext p
  unfold naturalPull
  rw [onePos_intertwine x (1:ZMod 2) (fun p=>v p.rev),root_one_two_re]
  exact (by simpa only [Fin.rev_rev] using revOnePos_natural (-1) v (p x).rev)

theorem mixedPull_intertwine (x y:Fin n) (hxy:x≠y) (v:Fin n→ℂ) :
    sectorLap (singleCharge x (1:ZMod 2)) (mixedPull x y v)=
      mixedPull x y (naturalMat (-1) v) := by
  funext p
  exact sector_mixed_intertwine v x y hxy p

theorem naturalPull_shift (x:Fin n) (v:Fin n→ℂ) (t:ℝ) :
    naturalPull x (fun i=>naturalMat (-1) v i-(t:ℂ)*v i)=
      fun p=>sectorLap (singleCharge x (1:ZMod 2)) (naturalPull x v) p-(t:ℂ)*naturalPull x v p := by
  rw [naturalPull_intertwine]
  rfl

theorem mixedPull_shift (x y:Fin n) (hxy:x≠y) (v:Fin n→ℂ) (t:ℝ) :
    mixedPull x y (fun i=>naturalMat (-1) v i-(t:ℂ)*v i)=
      fun p=>sectorLap (singleCharge x (1:ZMod 2)) (mixedPull x y v) p-(t:ℂ)*mixedPull x y v p := by
  rw [mixedPull_intertwine x y hxy]
  funext p
  unfold mixedPull mixedVec
  ring

theorem orth_from_shift (r : Fin n→ZMod 2) (T : (Fin n→ℂ)→(Perm n→ℂ))
    (hT : ∀ (v:Fin n→ℂ) (t:ℝ), T (fun i=>naturalMat (-1) v i-(t:ℂ)*v i)=
      fun p=>sectorLap r (T v) p-(t:ℂ)*T v p)
    (u:Perm n→ℂ) (lam:ℝ) (hL:lam<beta2 n)
    (he:sectorLap r u=fun p=>(lam:ℂ)*u p) :
    ∀ v:Fin n→ℂ,posInner (T v) u=0 := by
  intro v
  obtain ⟨w,hw⟩ := natural_shift_surjective hL v
  rw [←hw,hT w lam,posInner_sub_left,posInner_real_left,sectorInner_symm,he,posInner_real_right,sub_self]

theorem single_low_bond_means (x:Fin (n+1)) (u:Perm (n+1)→ℂ) (lam:ℝ)
    (hL:lam<beta2 (n+1))
    (he:sectorLap (singleCharge x (1:ZMod 2)) u=fun p=>(lam:ℂ)*u p) :
    ∀ B:Bond (n+1),fiberMean B (lift (singleCharge x (1:ZMod 2)) u)=0 := by
  apply all_bond_mean_single
  · exact orth_from_shift _ (naturalPull x) (naturalPull_shift x) u lam hL he atZero
  · intro y hxy
    exact orth_from_shift _ (mixedPull x y) (mixedPull_shift x y hxy) u lam hL he atZero

theorem deckNorm_lift (r : Fin n→ZMod m) (u:Perm n→ℂ) :
    deckNorm (lift r u)=(m:ℝ)^n*posNorm u := by
  unfold deckNorm posNorm
  rw [deckInner_lift]
  simp only [ite_true]
  have h : (m:ℂ)^n=Complex.ofReal ((m:ℝ)^n) := by norm_cast
  rw [h,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem deckEnergy_lift (r : Fin n→ZMod m) (u:Perm n→ℂ) :
    deckEnergy (lift r u)=(m:ℝ)^n*posEnergy r u := by
  unfold deckEnergy posEnergy
  have h : lap (lift r u)=lift r (sectorLap r u) := funext (sector_intertwines r u)
  rw [h,deckInner_lift]
  simp only [ite_true]
  have hc : (m:ℂ)^n=Complex.ofReal ((m:ℝ)^n) := by norm_cast
  rw [hc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

/-- One charged label cannot produce a below-natural eigenvalue: all its
bond means then vanish by the actual mixed intertwiner. -/
theorem single_sector_bound (x:Fin (n+1)) (hsmall:
    ∀ f:Deck 2 n→ℂ,deckMean f=0→beta2 n*deckNorm f≤deckEnergy f)
    (hratio: n*beta2 (n+1) ≤ (n+1:ℝ)*beta2 n) (hn:0<n) :
    ∀ u:Perm (n+1)→ℂ,beta2 (n+1)*posNorm u≤posEnergy (singleCharge x (1:ZMod 2)) u := by
  apply sector_bound_of_eigen
  intro lam u hu he
  by_contra hbad
  have hl : lam<beta2 (n+1) := lt_of_not_ge hbad
  have hmeans := single_low_bond_means x u lam hl he
  have hh := all_bond_amplification_deck (lift (singleCharge x (1:ZMod 2)) u) (beta2 n) hsmall hmeans
  rw [deckNorm_lift,deckEnergy_lift,posEnergy_eigen _ _ lam he] at hh
  have hnrm := posNorm_pos hu
  have hpw : (0:ℝ)<(2:ℝ)^(n+1) := by positivity
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hlt : (n:ℝ)*lam < (n:ℝ)*beta2 (n+1) := mul_lt_mul_of_pos_left hl hn'
  have hr : (n:ℝ)*lam < (n+1:ℝ)*beta2 n := lt_of_lt_of_le hlt hratio
  have hc := mul_lt_mul_of_pos_right hr (mul_pos hpw hnrm)
  push_cast at hh
  nlinarith

end
end Pancake
