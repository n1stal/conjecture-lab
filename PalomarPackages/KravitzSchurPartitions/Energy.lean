module
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Perm

@[expose] public section
open scoped BigOperators
namespace Kravitz
variable {n : ℕ}

def alpha (lam : Fin n → ℕ) (p : Equiv.Perm (Fin n)) (i : Fin n) : ℤ :=
  (lam i : ℤ) - (i.val : ℤ) + ((p i).val : ℤ)

def energy (lam : Fin n → ℕ) (p : Equiv.Perm (Fin n)) : ℤ :=
  ∑ i, alpha lam p i ^ 2

def Valid (lam : Fin n → ℕ) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, 0 < alpha lam p i

instance (lam : Fin n → ℕ) (p : Equiv.Perm (Fin n)) : Decidable (Valid lam p) :=
  inferInstanceAs (Decidable (∀ i, 0 < alpha lam p i))

theorem inversion {p : Equiv.Perm (Fin n)} (hp : p ≠ Equiv.refl _) :
    ∃ i j, i < j ∧ p j < p i := by
  by_contra! h
  have hm : StrictMono p := by
    intro i j hij
    exact lt_of_le_of_ne (h i j hij) (fun he => (ne_of_lt hij) (p.injective he))
  exact hp (Equiv.ext fun i => congrFun hm.eq_id i)

theorem valid_swap {lam : Fin n → ℕ} (hm : Antitone lam)
    {p : Equiv.Perm (Fin n)} (hv : Valid lam p) {i j : Fin n}
    (hij : i < j) (hinv : p j < p i) :
    Valid lam ((Equiv.swap i j).trans p) := by
  intro k
  by_cases hi : k = i
  · subst k
    have h := hv j
    have hL := hm hij.le
    have hI : i.val < j.val := hij
    simp [alpha, Equiv.swap_apply_left] at h ⊢
    omega
  by_cases hj : k = j
  · subst k
    have h := hv j
    have hP : (p j).val < (p i).val := hinv
    simp [alpha, Equiv.swap_apply_right] at h ⊢
    omega
  simpa [alpha, Equiv.swap_apply_of_ne_of_ne hi hj] using hv k

theorem energy_swap {lam : Fin n → ℕ} {p : Equiv.Perm (Fin n)}
    {i j : Fin n} (hij : i < j) :
    energy lam p - energy lam ((Equiv.swap i j).trans p) =
      2 * (((p i).val : ℤ) - ((p j).val : ℤ)) *
        ((lam i : ℤ) - (lam j : ℤ) + (j.val : ℤ) - (i.val : ℤ)) := by
  classical
  let f : Fin n → ℤ := fun k => alpha lam p k ^ 2 -
    alpha lam ((Equiv.swap i j).trans p) k ^ 2
  have hz : ∀ k ∈ (Finset.univ.erase i).erase j, f k = 0 := by
    intro k hk
    have hn := Finset.mem_erase.mp hk
    have hn' := Finset.mem_erase.mp hn.2
    simp [f, alpha, Equiv.swap_apply_of_ne_of_ne hn'.1 hn.1]
  rw [energy, energy, ← Finset.sum_sub_distrib]
  change (∑ k, f k) = _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨(ne_of_lt hij).symm, Finset.mem_univ j⟩)]
  rw [Finset.sum_eq_zero hz, zero_add]
  simp [f, alpha, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

theorem energy_swap_lt {lam : Fin n → ℕ} (hm : Antitone lam)
    {p : Equiv.Perm (Fin n)} {i j : Fin n} (hij : i < j) (hinv : p j < p i) :
    energy lam ((Equiv.swap i j).trans p) < energy lam p := by
  have hI : i.val < j.val := hij
  have hP : (p j).val < (p i).val := hinv
  have hL := hm hij.le
  have h1 : 0 < ((p i).val : ℤ) - ((p j).val : ℤ) := by omega
  have h2 : 0 < (lam i : ℤ) - (lam j : ℤ) + (j.val : ℤ) - (i.val : ℤ) := by omega
  have hh := energy_swap (lam:=lam) (p:=p) hij
  have hp : 0 < 2 * (((p i).val : ℤ) - ((p j).val : ℤ)) *
        ((lam i : ℤ) - (lam j : ℤ) + (j.val : ℤ) - (i.val : ℤ)) := by positivity
  omega

theorem energy_refl_lt {lam : Fin n → ℕ} (hm : Antitone lam)
    {p : Equiv.Perm (Fin n)} (hp : p ≠ Equiv.refl _) :
    energy lam (Equiv.refl _) < energy lam p := by
  classical
  -- Finite descent, with energy a nonnegative integer.
  have hn : ∀ q : Equiv.Perm (Fin n), 0 ≤ energy lam q := by
    intro q
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  let k := (energy lam p).toNat
  suffices h : ∀ k : ℕ, ∀ q : Equiv.Perm (Fin n),
      (energy lam q).toNat = k → q ≠ Equiv.refl _ →
      energy lam (Equiv.refl _) < energy lam q from h k p rfl hp
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro q hq hne
    obtain ⟨i,j,hij,hinv⟩ := inversion hne
    let q' := (Equiv.swap i j).trans q
    have hl : energy lam q' < energy lam q := energy_swap_lt hm hij hinv
    by_cases he : q' = Equiv.refl _
    · simpa [he] using hl
    · have hnat : (energy lam q').toNat < k := by
        have h0 := hn q'
        have h1 := hn q
        omega
      exact lt_trans (ih _ hnat q' rfl he) hl

theorem exists_valid_nontriv {lam : Fin n → ℕ} (hp : ∀ i, 0 < lam i)
    {i j : Fin n} (hij : i.val + 1 = j.val) (hj : 2 ≤ lam j) :
    ∃ p : Equiv.Perm (Fin n), Valid lam p ∧ p ≠ Equiv.refl _ := by
  have hne : i ≠ j := by
    intro h
    subst j
    omega
  refine ⟨Equiv.swap i j, ?_, ?_⟩
  · intro k
    by_cases hi : k = i
    · subst k
      have h := hp i
      simp [alpha]
      omega
    by_cases hk : k = j
    · subst k
      simp [alpha]
      omega
    simpa [alpha, Equiv.swap_apply_of_ne_of_ne hi hk] using (show (0:ℤ) < (lam k : ℤ) by exact_mod_cast hp k)
  · intro h
    have hh := Equiv.congr_fun h i
    simp at hh
    exact hne hh.symm

theorem min_valid_odd {lam : Fin n → ℕ} (hm : Antitone lam)
    (h0 : ∃ p : Equiv.Perm (Fin n), Valid lam p ∧ p ≠ Equiv.refl _) :
    ∃ p : Equiv.Perm (Fin n), Valid lam p ∧ p ≠ Equiv.refl _ ∧
      (∀ q : Equiv.Perm (Fin n), Valid lam q → q ≠ Equiv.refl _ →
        energy lam p ≤ energy lam q) ∧
      (∀ q : Equiv.Perm (Fin n), Valid lam q → energy lam q = energy lam p →
        Equiv.Perm.sign q = -1) := by
  classical
  let S : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun p => Valid lam p ∧ p ≠ Equiv.refl _)
  have hS : S.Nonempty := by
    obtain ⟨p,hp,hne⟩ := h0
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,hne⟩⟩
  obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image S (energy lam) hS
  have hpg := (Finset.mem_filter.mp hp).2
  refine ⟨p,hpg.1,hpg.2,?_,?_⟩
  · intro q hq hn
    exact hmin q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq,hn⟩)
  · intro q hq heq
    have hne : q ≠ Equiv.refl _ := by
      intro h
      have hh := energy_refl_lt hm hpg.2
      rw [h] at heq
      omega
    obtain ⟨i,j,hij,hinv⟩ := inversion hne
    let q' := (Equiv.swap i j).trans q
    have hv := valid_swap hm hq hij hinv
    have hl := energy_swap_lt hm hij hinv
    have hrefl : q' = Equiv.refl _ := by
      by_contra hn
      have hle := hmin q' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv,hn⟩)
      change energy lam q' < energy lam q at hl
      omega
    -- q is literally the transposition used to eliminate its inversion.
    have he : q = Equiv.swap i j := by
      apply Equiv.ext
      intro k
      have hh := Equiv.congr_fun hrefl (Equiv.swap i j k)
      simpa [q'] using hh
    rw [he, Equiv.Perm.sign_swap (ne_of_lt hij)]
end Kravitz
