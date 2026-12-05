module
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace BenkoskiErdos1974
open Finset
open scoped BigOperators Classical

/-- The ordinary sum of the members of a finite set of divisors. -/
def divisorSubsetSum (A : Finset ℕ) : ℕ := ∑ d ∈ A, d

/-- Property P, as defined by Benkoski and Erdős on p.617. -/
def HasP (n : ℕ) : Prop :=
  ∀ A B : Finset ℕ, A ⊆ n.divisors → B ⊆ n.divisors →
    divisorSubsetSum A = divisorSubsetSum B → A = B

/-- Their literal primitive bad integers u_i, p.620. -/
def PrimitiveBad (n : ℕ) : Prop :=
  0 < n ∧ ¬ HasP n ∧ ∀ m : ℕ, m ∣ n → m < n → HasP m

def SquarefreeBad (n : ℕ) : Prop := Squarefree n ∧ PrimitiveBad n

noncomputable def primitiveSet (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter SquarefreeBad

noncomputable def primitiveCount (N : ℕ) : ℕ := (primitiveSet N).card

def primeWindow (T y : ℕ) : Finset ℕ :=
  (Icc (T + 1) y).filter Nat.Prime

noncomputable def primeWeight (p : ℕ) : ℝ := (3/2 : ℝ) / ((p : ℝ) + 3/2)

noncomputable def weightedRecip (u : ℕ) : ℝ :=
  (3/2 : ℝ)^u.primeFactors.card / (u : ℝ)

lemma weightedRecip_nonneg (u : ℕ) : 0 ≤ weightedRecip u := by
  unfold weightedRecip
  positivity

lemma mem_primitiveSet {N u : ℕ} :
    u ∈ primitiveSet N ↔ 1 ≤ u ∧ u ≤ N ∧ SquarefreeBad u := by
  simp [primitiveSet, and_assoc]

lemma primeWindow_members {T y p : ℕ} (hp : p ∈ primeWindow T y) :
    T < p ∧ p ≤ y ∧ Nat.Prime p := by
  rcases Finset.mem_filter.mp hp with ⟨h,hp⟩
  rcases Finset.mem_Icc.mp h with ⟨hl,hu⟩
  exact ⟨by omega,hu,hp⟩

lemma primeWeight_bounds (p : ℕ) : 0 ≤ primeWeight p ∧ primeWeight p ≤ 1 := by
  unfold primeWeight
  constructor
  · positivity
  · apply (div_le_one (by positivity : 0 < (p:ℝ) + 3/2)).2
    have hp : (0:ℝ) ≤ (p:ℝ) := by positivity
    linarith

lemma hasP_one : HasP 1 := by
  intro A B hA hB hs
  rw [Nat.divisors_one] at hA hB
  rcases Finset.subset_singleton_iff.mp hA with rfl | rfl <;>
    rcases Finset.subset_singleton_iff.mp hB with rfl | rfl <;>
    simp_all [divisorSubsetSum]

lemma hasP_dvd {n m : ℕ} (hn : n ≠ 0) (hd : m ∣ n) (h : HasP n) : HasP m := by
  intro A B hA hB hs
  have hsub := Nat.divisors_subset_of_dvd hn hd
  exact h A B (hA.trans hsub) (hB.trans hsub) hs

lemma primitiveBad_gt_one {u : ℕ} (hu : PrimitiveBad u) : 1 < u := by
  by_contra h
  have he : u = 1 := by rcases hu with ⟨hpos,_⟩; omega
  exact hu.2.1 (by simpa [he] using hasP_one)

/-- Every positive number failing P has a primitive bad divisor. -/
lemma exists_primitive_dvd {n : ℕ} (hn : 0 < n) (h : ¬ HasP n) :
    ∃ u : ℕ, u ∣ n ∧ PrimitiveBad u := by
  classical
  have hex : ∃ u : ℕ, 0 < u ∧ u ∣ n ∧ ¬ HasP u := ⟨n,hn,dvd_rfl,h⟩
  let u := Nat.find hex
  have hu : 0 < u ∧ u ∣ n ∧ ¬ HasP u := Nat.find_spec hex
  refine ⟨u,hu.2.1,hu.1,hu.2.2,?_⟩
  intro m hm hlt
  by_contra hmp
  have hm0 : 0 < m := by
    have hn0 : n ≠ 0 := Nat.ne_of_gt hn
    have hmd : m ∣ n := hm.trans hu.2.1
    by_contra hz
    have hmz : m = 0 := by omega
    simp [hmz,hn0] at hmd
  exact Nat.find_min hex (show m < Nat.find hex from hlt) ⟨hm0,hm.trans hu.2.1,hmp⟩

lemma hasP_pigeonhole {n : ℕ} (hP : HasP n) :
    2^n.divisors.card ≤ divisorSubsetSum n.divisors + 1 := by
  have hinj : Set.InjOn divisorSubsetSum (↑n.divisors.powerset : Set (Finset ℕ)) := by
    intro A hA B hB hs
    exact hP A B (mem_powerset.mp hA) (mem_powerset.mp hB) hs
  have hc := Finset.card_image_of_injOn hinj
  have hsub : n.divisors.powerset.image divisorSubsetSum ⊆
      Finset.range (divisorSubsetSum n.divisors + 1) := by
    intro k hk
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hk
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    unfold divisorSubsetSum
    exact Finset.sum_le_sum_of_subset_of_nonneg (mem_powerset.mp hA)
      (fun _ _ _ => Nat.zero_le _)
  have he := Finset.card_le_card hsub
  rw [hc, Finset.card_powerset, Finset.card_range] at he
  exact he

lemma divisor_sum_le_square (n : ℕ) : divisorSubsetSum n.divisors ≤ n^2 := by
  simpa only [divisorSubsetSum, ArithmeticFunction.sigma_one_apply] using
    (ArithmeticFunction.sigma_le_pow_succ 1 n)

lemma divisor_card_squarefree {n : ℕ} (hn : Squarefree n) :
    n.divisors.card = 2^n.primeFactors.card := by
  rw [Nat.card_divisors hn.ne_zero]
  calc
    (∏ p ∈ n.primeFactors, (n.factorization p + 1)) =
        ∏ _p ∈ n.primeFactors, (2:ℕ) := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [Nat.factorization_eq_one_of_squarefree hn
        (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
    _ = 2^n.primeFactors.card := by simp

lemma primeProd_squarefree (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (∏ p ∈ S,p) := by
  have h := Nat.squarefree_prod_primeFactors (∏ p ∈ S,p)
  rw [Nat.primeFactors_prod hs] at h
  exact h

lemma primeProd_pos {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) :
    0 < ∏ p ∈ S,p :=
  Finset.prod_pos fun p hp => (hs p hp).pos

lemma primeProd_divides {S R : Finset ℕ} (h : S ⊆ R) :
    (∏ p ∈ S,p) ∣ (∏ p ∈ R,p) :=
  Finset.prod_dvd_prod_of_subset _ _ _ h

lemma primeProd_le_pow {S : Finset ℕ} {y : ℕ} (h : ∀p∈S,p≤y) :
    (∏ p ∈ S,p) ≤ y^S.card := by
  calc
    (∏ p ∈ S,p) ≤ ∏ _p ∈ S,y :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) h
    _ = y^S.card := by simp

lemma squarefree_dvd_primeProd_iff {S : Finset ℕ} {u : ℕ}
    (hs : ∀p∈S,Nat.Prime p) (hu : Squarefree u) :
    u ∣ (∏ p ∈ S,p) ↔ u.primeFactors ⊆ S := by
  have h := Nat.prod_primeFactors_dvd_iff
    (n:=u) (k:=∏p∈S,p) (Nat.ne_of_gt (primeProd_pos hs))
  rw [Nat.prod_primeFactors_of_squarefree hu,Nat.primeFactors_prod hs] at h
  exact h

lemma primitive_pow_bound {u j : ℕ} (hu : SquarefreeBad u) (hj : u ≤ 2^j) :
    2^u.primeFactors.card ≤ 4*j+2 := by
  classical
  obtain ⟨p,hp⟩ := Nat.nonempty_primeFactors.mpr (primitiveBad_gt_one hu.2)
  let S := u.primeFactors.erase p
  let m : ℕ := ∏ q ∈ S,q
  have hprime : ∀ q ∈ S, Nat.Prime q := by
    intro q hq
    exact Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
  have hpos : 0 < m := primeProd_pos hprime
  have hpprime := Nat.prime_of_mem_primeFactors hp
  have hum : u = p*m := calc
    u = ∏ q ∈ u.primeFactors,q := (Nat.prod_primeFactors_of_squarefree hu.1).symm
    _ = p*m := (Finset.mul_prod_erase u.primeFactors (fun q : ℕ => q) hp).symm
  have hmle : m ≤ u := by rw [hum]; nlinarith [hpprime.two_le]
  have hmlt : m < u := by rw [hum]; nlinarith [hpprime.two_le]
  have hmdvd : m ∣ u := ⟨p, by rw [hum,mul_comm]⟩
  have hP := hu.2.2.2 m hmdvd hmlt
  have hsf : Squarefree m := primeProd_squarefree S hprime
  have hcard : m.primeFactors.card + 1 = u.primeFactors.card := by
    dsimp [m]
    rw [Nat.primeFactors_prod hprime]
    dsimp [S]
    rw [Finset.card_erase_of_mem hp]
    have hpos := Finset.card_pos.mpr (⟨p,hp⟩ : u.primeFactors.Nonempty)
    omega
  have hcount := hasP_pigeonhole hP
  rw [divisor_card_squarefree hsf] at hcount
  have hmj : m ≤ 2^j := hmle.trans hj
  have hsq : m^2 ≤ (2^j)^2 := Nat.pow_le_pow_left hmj 2
  have hcount' : 2^(2^m.primeFactors.card) ≤ 2^(2*j+1) := by
    calc
      2^(2^m.primeFactors.card) ≤ divisorSubsetSum m.divisors + 1 := hcount
      _ ≤ m^2 + 1 := Nat.add_le_add_right (divisor_sum_le_square m) 1
      _ ≤ (2^j)^2 + 1 := Nat.add_le_add_right hsq 1
      _ ≤ 2^(2*j+1) := by
        rw [← pow_mul, pow_add, pow_one, Nat.mul_comm j 2]
        have hpos : 0 < (2:ℕ)^(2*j) := pow_pos (by omega) _
        omega
  have he : 2^m.primeFactors.card ≤ 2*j+1 :=
    (pow_le_pow_iff_right₀ (show (1:ℕ)<2 by omega)).mp hcount'
  rw [← hcard,pow_add,pow_one]
  omega

end BenkoskiErdos1974
