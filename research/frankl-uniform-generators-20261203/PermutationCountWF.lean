import GeoBranchAmplifyWF
import Mathlib.Data.Fintype.Perm
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklGeo
open FranklGeoBranch
variable {I : Type} [Fintype I] [DecidableEq I]

def hit (T S : Finset I) (e : Equiv.Perm I) : Prop := ∀ i∈S,e i∈T
instance (T S : Finset I) : DecidablePred (hit T S) := fun _=>Classical.propDecidable _
def slots (T S : Finset I) : Finset (Equiv.Perm I) :=
  Finset.univ.filter (hit T S)

@[simp] theorem mem_slots {T S : Finset I} {e : Equiv.Perm I} :
    e∈slots T S ↔ hit T S e := by simp [slots]

theorem hits_insert (T S : Finset I) (i j : I) (hi : i∉S) (hj : j∉S) :
    (slots T (insert i S)).card = (slots T (insert j S)).card := by
  classical
  let k := Equiv.swap i j
  let e : Equiv.Perm I ≃ Equiv.Perm I :=
    {toFun := fun σ=>k.trans σ
     invFun := fun σ=>k.symm.trans σ
     left_inv := by intro σ; ext x; simp [k]
     right_inv := by intro σ; ext x; simp [k]}
  change occ (hit T (insert i S)) = occ (hit T (insert j S))
  apply occ_equiv e
  intro σ
  have hs (x : I) (hx : x∈S) : k x=x :=
    Equiv.swap_apply_of_ne_of_ne (by intro h; exact hi (h ▸ hx)) (by intro h; exact hj (h ▸ hx))
  have hii : k i=j := Equiv.swap_apply_left i j
  have hjj : k j=i := Equiv.swap_apply_right i j
  constructor
  · intro h x hx
    change σ (k x)∈T
    rcases Finset.mem_insert.mp hx with hx|hx
    · subst x; rw [hjj]; exact h i (Finset.mem_insert_self _ _)
    · rw [hs x hx]; exact h x (Finset.mem_insert_of_mem hx)
  · intro h x hx
    rcases Finset.mem_insert.mp hx with hx|hx
    · subst x
      have h' := h j (Finset.mem_insert_self _ _)
      change σ (k j)∈T at h'
      simpa [hjj] using h'
    · have h' := h x (Finset.mem_insert_of_mem hx)
      change σ (k x)∈T at h'
      rwa [hs x hx] at h'

theorem hit_image_card (T S : Finset I) (σ : Equiv.Perm I) (hs : hit T S σ) :
    (T.card:ℕ) ≥ S.card := by
  have h : S.image σ ⊆ T := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact hs i hi
  have hcard := Finset.card_le_card h
  rw [Finset.card_image_of_injective S σ.injective] at hcard
  exact hcard

theorem preimage_card (T : Finset I) (σ : Equiv.Perm I) :
    ((Finset.univ : Finset I).filter (fun i=>σ i∈T)).card = T.card := by
  classical
  have h : (Finset.univ : Finset I).filter (fun i=>σ i∈T) = T.image σ.symm := by
    ext i
    constructor
    · intro hi; have h' := (Finset.mem_filter.mp hi).2
      exact Finset.mem_image.mpr ⟨σ i,h',σ.symm_apply_apply i⟩
    · intro hi; obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      simp [hj]
  rw [h,Finset.card_image_of_injective T σ.symm.injective]

/-- Exact sampling-without-replacement recurrence, proved by double counting
extensions of a partially specified domain set. -/
theorem slots_recurrence (T S : Finset I) (i : I) (hi : i∉S) :
    (Fintype.card I-S.card)*(slots T (insert i S)).card =
      (T.card-S.card)*(slots T S).card := by
  classical
  let J := (Finset.univ : Finset I) \ S
  have hj : ∀ j∈J, j∉S := fun j hj=>(Finset.mem_sdiff.mp hj).2
  have hleft : ∑ j∈J,(slots T (insert j S)).card =
      (Fintype.card I-S.card)*(slots T (insert i S)).card := by
    calc
      _ = ∑ _j∈J,(slots T (insert i S)).card := Finset.sum_congr rfl
        (fun j hj' =>hits_insert T S j i (hj j hj') hi)
      _ = _ := by simp [J,Finset.card_sdiff_of_subset (Finset.subset_univ S)]
  have hright (σ : Equiv.Perm I) :
      ∑ j∈J,(if hit T (insert j S) σ then 1 else 0 : ℕ) =
        if hit T S σ then T.card-S.card else 0 := by
    by_cases hs : hit T S σ
    · have he (j : I) : hit T (insert j S) σ ↔ σ j∈T := by
        constructor
        · intro h; exact h j (Finset.mem_insert_self _ _)
        · intro h x hx
          rcases Finset.mem_insert.mp hx with rfl|hx
          · exact h
          · exact hs x hx
      simp only [he,show (if hit T S σ then T.card-S.card else 0) = T.card-S.card by simp [hs],←Finset.card_filter]
      let P := (Finset.univ : Finset I).filter (fun j=>σ j∈T)
      have hS : S⊆P := by intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs j hj⟩
      have hp : J.filter (fun j=>σ j∈T) = P\S := by ext j; simp [J,P]; tauto
      rw [hp,Finset.card_sdiff_of_subset hS]
      exact congrArg (fun n=>n-S.card) (preimage_card T σ)
    · have he (j : I) : ¬hit T (insert j S) σ := by
        intro h; exact hs (fun x hx=>h x (Finset.mem_insert_of_mem hx))
      simp [he,hs]
  have hmid : ∑ j∈J,(slots T (insert j S)).card =
      (slots T S).card*(T.card-S.card) := by
    unfold slots
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    simp only [hright]
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    rw [←Finset.card_filter]
    congr 1
  rw [←hleft,hmid,mul_comm]

theorem slots_single (T : Finset I) (i : I) :
    Fintype.card I*(slots T {i}).card = T.card*Fintype.card (Equiv.Perm I) := by
  have h := slots_recurrence T ∅ i (by simp)
  have he : slots T ∅ = Finset.univ := by ext σ; simp [hit]
  simpa [he] using h

/-- The probability that all ℓ images avoid a marker is at most the ℓth
power of the fraction of nonmarkers. -/
theorem slots_bound (T S : Finset I) (hI : 0<Fintype.card I) :
    ((slots T S).card:ℝ) ≤ (Fintype.card (Equiv.Perm I):ℝ) *
      ((T.card:ℝ)/Fintype.card I)^S.card := by
  classical
  let n : ℝ := Fintype.card I
  let m : ℝ := T.card
  let N : ℝ := Fintype.card (Equiv.Perm I)
  have hn : 0<n := by dsimp [n]; exact_mod_cast hI
  have hm : m≤n := by dsimp [m,n]; exact_mod_cast Finset.card_le_univ T
  induction S using Finset.induction_on with
  | empty => have he : slots T ∅ = Finset.univ := by ext σ; simp [hit]
             simp [he]
  | insert i S hi ih =>
    have hS : S.card<Fintype.card I := by
      rw [←Finset.card_univ]
      exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.subset_univ S)).2 ⟨i,Finset.mem_univ _,hi⟩)
    have hSn : (S.card:ℝ)<n := by dsimp [n]; exact_mod_cast hS
    have hrec := slots_recurrence T S i hi
    have hN0 : 0≤N := by positivity
    have hm0 : 0≤m := by positivity
    by_cases hs : S.card≤T.card
    · have hsN : S.card≤Fintype.card I := hS.le
      have hrec' : (n-S.card)*((slots T (insert i S)).card:ℝ)=
          (m-S.card)*((slots T S).card:ℝ) := by
        dsimp [n,m]
        exact_mod_cast hrec
      have hs' : (m-S.card)/(n-S.card) ≤ m/n := by
        rw [div_le_div_iff₀ (by linarith) hn]
        nlinarith [mul_le_mul_of_nonneg_right hm (show 0≤(S.card:ℝ) by positivity)]
      have ha : ((slots T (insert i S)).card:ℝ) = ((slots T S).card:ℝ)*((m-S.card)/(n-S.card)) := by
        field_simp [show n-(S.card:ℝ)≠0 by linarith]
        linarith
      rw [ha,Finset.card_insert_of_notMem hi,pow_succ]
      calc
        _ ≤ ((slots T S).card:ℝ)*(m/n) := mul_le_mul_of_nonneg_left hs' (by positivity)
        _ ≤ N*(m/n)^S.card*(m/n) := mul_le_mul_of_nonneg_right ih (div_nonneg hm0 hn.le)
        _ = _ := by dsimp [N,m,n]; ring
    · have hh : slots T (insert i S)=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro σ hσ
        have hhit : hit T S σ := fun j hj=>((mem_slots.mp hσ) j (Finset.mem_insert_of_mem hj))
        exact hs (hit_image_card T S σ hhit)
      rw [hh,Finset.card_empty,Nat.cast_zero]
      positivity

#print axioms slots_bound
#print axioms slots_single
end FranklGeo
