module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! A uniform bound for the number of positive divisors, sufficient for
the arithmetic-progression pencils.  All estimates are integer estimates:
the fourth power of the divisor count is at most an absolute constant
times the integer itself. -/
@[expose] public section

namespace SimonovitsSos

private theorem succ_le_two (a : ℕ) : a + 1 ≤ 2^a := by
  induction a with
  | zero => norm_num
  | succ a ih =>
    rw [pow_succ]
    omega

private theorem succ_four_le_sixteen (a : ℕ) : (a+1)^4 ≤ 16^a := by
  calc
    (a+1)^4 ≤ (2^a)^4 := Nat.pow_le_pow_left (succ_le_two a) 4
    _ = (2^4)^a := by rw [← pow_mul, ← pow_mul, Nat.mul_comm a 4]
    _ = 16^a := by norm_num

private theorem succ_four_le_two (a : ℕ) : (a+1)^4 ≤ 2^(a+16) := by
  induction a with
  | zero => norm_num
  | succ a ih =>
    change (a+2)^4 ≤ 2^(a+1+16)
    by_cases ha : a < 7
    · interval_cases a <;> norm_num
    · have hm : (a+2)*8 ≤ (a+1)*9 := by omega
      have hp := Nat.pow_le_pow_left hm 4
      simp only [mul_pow] at hp
      norm_num at hp
      have hstep : (a+2)^4 ≤ 2*(a+1)^4 := by omega
      calc
        (a+2)^4 ≤ 2*(a+1)^4 := hstep
        _ ≤ 2*2^(a+16) := Nat.mul_le_mul_left _ ih
        _ = 2^(a+1+16) := by
          rw [show a+1+16=a+16+1 by omega]
          exact (mul_comm (2:ℕ) (2^(a+16))).trans (pow_succ (2:ℕ) (a+16)).symm

/-- Inject each actual divisor into the finite product of exponent ranges.
No assumption on the number of distinct prime divisors is made. -/
private theorem divisor_card_le_prod {g : ℕ} (hg : g ≠ 0) :
    g.divisors.card ≤ ∏ p ∈ g.primeFactors, (g.factorization p + 1) := by
  classical
  have hdvd (d : g.divisors) : d.val ∣ g := Nat.dvd_of_mem_divisors d.property
  have hnz (d : g.divisors) : d.val ≠ 0 := ne_zero_of_dvd_ne_zero hg (hdvd d)
  have hle (d : g.divisors) : d.val.factorization ≤ g.factorization :=
    (Nat.factorization_le_iff_dvd (hnz d) hg).mpr (hdvd d)
  let T := ∀ p : g.primeFactors, Fin (g.factorization p.val + 1)
  let f : g.divisors → T := fun d p =>
    ⟨d.val.factorization p.val, Nat.lt_succ_of_le (hle d p.val)⟩
  have hinj : Function.Injective f := by
    intro d e h
    apply Subtype.ext
    apply Nat.eq_of_factorization_eq (hnz d) (hnz e)
    intro p
    by_cases hp : p ∈ g.primeFactors
    · exact congrArg Fin.val (congrFun h ⟨p,hp⟩)
    · have hz : g.factorization p = 0 := by
        apply Finsupp.notMem_support_iff.mp
        simpa only [Nat.support_factorization] using hp
      have hd := hle d p
      have he := hle e p
      omega
  have hcard := Fintype.card_le_of_injective f hinj
  change Fintype.card (↥g.divisors) ≤
    Fintype.card (∀ p : g.primeFactors, Fin (g.factorization p.val + 1)) at hcard
  rw [Fintype.card_coe, Fintype.card_pi] at hcard
  simp only [Fintype.card_fin] at hcard
  have heq : (∏ p : g.primeFactors, (g.factorization p.val + 1)) =
      ∏ p ∈ g.primeFactors, (g.factorization p + 1) :=
    Finset.prod_coe_sort g.primeFactors (fun p : ℕ => g.factorization p + 1)
  exact hcard.trans_eq heq

private def primePenalty (p : ℕ) : ℕ := if p < 16 then 2^16 else 1

private theorem local_four_bound {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (a+1)^4 ≤ primePenalty p * p^a := by
  by_cases hs : p < 16
  · simp [primePenalty, hs]
    calc
      (a+1)^4 ≤ 2^(a+16) := succ_four_le_two a
      _ = 2^16 * 2^a := by rw [pow_add]; ac_rfl
      _ ≤ 2^16 * p^a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp.two_le a)
  · simpa [primePenalty, hs] using
      (succ_four_le_sixteen a).trans (Nat.pow_le_pow_left (by omega : 16 ≤ p) a)

private theorem penalty_product (P : Finset ℕ) :
    (∏ p ∈ P, primePenalty p) ≤ (2^16)^16 := by
  classical
  have hsub : P.filter (fun p => p < 16) ⊆ Finset.range 16 := by
    intro p hp
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  have hc : (P.filter (fun p => p < 16)).card ≤ 16 := by
    simpa only [Finset.card_range] using Finset.card_le_card hsub
  calc
    (∏ p ∈ P, primePenalty p) =
        ∏ _p ∈ P.filter (fun p => p < 16), (2:ℕ)^16 := by
      simpa only [primePenalty] using
        (Finset.prod_filter (s := P) (fun p => p < 16) (fun _ => (2:ℕ)^16)).symm
    _ = ((2:ℕ)^16)^(P.filter (fun p => p < 16)).card := by
      rw [Finset.prod_const]
    _ ≤ ((2:ℕ)^16)^16 := Nat.pow_le_pow_right (by norm_num) hc

/-- A fourth-power estimate with an explicit absolute constant. -/
theorem divisor_four_le {g : ℕ} (hg : 0 < g) :
    g.divisors.card^4 ≤ ((2:ℕ)^16)^16 * g := by
  have hcard := divisor_card_le_prod hg.ne'
  calc
    g.divisors.card^4 ≤ (∏ p ∈ g.primeFactors, (g.factorization p+1))^4 :=
      Nat.pow_le_pow_left hcard 4
    _ = ∏ p ∈ g.primeFactors, (g.factorization p+1)^4 := by
      rw [Finset.prod_pow]
    _ ≤ ∏ p ∈ g.primeFactors, primePenalty p * p^(g.factorization p) := by
      apply Finset.prod_le_prod
      intro p hp
      exact local_four_bound (Nat.prime_of_mem_primeFactors hp) _
    _ = (∏ p ∈ g.primeFactors, primePenalty p) *
        (∏ p ∈ g.primeFactors, p^(g.factorization p)) := by rw [Finset.prod_mul_distrib]
    _ = (∏ p ∈ g.primeFactors, primePenalty p) * g := by
      rw [← Nat.prod_primeFactors_pow_factorization hg.ne']
    _ ≤ ((2:ℕ)^16)^16 * g := Nat.mul_le_mul_right _ (penalty_product _)

/-- The square of the divisor count of any positive integer at most n
is bounded by one fixed constant times sqrt(n)+1. -/
theorem divisor_sq_le_sqrt : ∃ C : ℕ, ∀ {g n : ℕ}, 0 < g → g ≤ n →
    g.divisors.card^2 ≤ C*(n.sqrt+1) := by
  let C : ℕ := ((2:ℕ)^16)^16
  refine ⟨C, ?_⟩
  intro g n hg hgn
  have hC : 1 ≤ C := by norm_num [C]
  have hC2 : C ≤ C^2 := by
    rw [pow_two]
    simpa only [mul_one] using Nat.mul_le_mul_left C hC
  have hs : n ≤ (n.sqrt+1)^2 :=
    (Nat.le_succ n).trans (Nat.succ_le_succ_sqrt' n)
  have hpow : (g.divisors.card^2)^2 ≤ (C*(n.sqrt+1))^2 := by
    calc
      (g.divisors.card^2)^2 = g.divisors.card^4 := by ring
      _ ≤ C*g := divisor_four_le hg
      _ ≤ C*n := Nat.mul_le_mul_left C hgn
      _ ≤ C*(n.sqrt+1)^2 := Nat.mul_le_mul_left C hs
      _ ≤ C^2*(n.sqrt+1)^2 := Nat.mul_le_mul_right _ hC2
      _ = (C*(n.sqrt+1))^2 := (mul_pow _ _ _).symm
  exact (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (2:ℕ) ≠ 0)).mp hpow

#print axioms divisor_sq_le_sqrt
end SimonovitsSos
