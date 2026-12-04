module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
/-! Partial-fraction residue and exact universal roots. -/
namespace C19
noncomputable section
open Finset Polynomial
open scoped BigOperators Polynomial
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000

variable {J F : Type} [DecidableEq J] [Field F]

def residue (s : Finset J) (v : J → F) (i : J) : F :=
  v i^(s.card-1)/(∏ j ∈ s.erase i, (v i-v j))

theorem lagrange_monomial_zero (s : Finset J) (v : J → F)
    (hv : Set.InjOn v s) (k : ℕ) (hk : k+1 < s.card) :
    (∑ i ∈ s, v i^k/(∏ j ∈ s.erase i, (v i-v j))) = 0 := by
  have hdeg : (X^k : F[X]).degree < (s.card : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow]
    exact_mod_cast (show k<s.card by omega)
  have hh := Lagrange.coeff_eq_sum (s:=s) (v:=v) hv hdeg
  have hne : s.card-1 ≠ k := by omega
  simpa [Polynomial.coeff_X_pow, hne] using hh.symm

theorem lagrange_residue_sum (s : Finset J) (v : J → F)
    (hs : s.Nonempty) (hv : Set.InjOn v s) :
    (∑ i ∈ s, residue s v i) = 1 := by
  have hdeg : (X^(s.card-1) : F[X]).degree < (s.card : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow]
    exact_mod_cast (Nat.sub_lt (Finset.Nonempty.card_pos hs) (by decide : 0<1))
  have hh := Lagrange.coeff_eq_sum (s:=s) (v:=v) hv hdeg
  simpa [residue, Polynomial.coeff_X_pow_self] using hh.symm

theorem residue_nonzero (s : Finset J) (v : J → F)
    (hv : Set.InjOn v s) (i : J) (hi : i∈s) (hvi : v i≠0) :
    residue s v i ≠ 0 := by
  unfold residue
  apply div_ne_zero (pow_ne_zero _ hvi)
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hj).1
    ((hv hi (Finset.mem_erase.mp hj).2 he).symm))

/-- Cleared rational partial fraction polynomial. Use the evaluation
at distinct -1/v_i and the degree bound < card s. -/
def clearedResidue (s : Finset J) (v : J → F) : F[X] :=
  ∑ i ∈ s, C (residue s v i) *
    ∏ j ∈ s.erase i, (1 + C (v j) * X)

theorem clearedResidue_at_node (s : Finset J) (v : J → F)
    (hv : Set.InjOn v s) (hn : ∀ i∈s, v i ≠ 0) (k : J) (hk : k∈s) :
    (clearedResidue s v).eval (-(v k)⁻¹) = 1 := by
  unfold clearedResidue
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
  rw [Finset.sum_eq_single k]
  · have he : (∏ j ∈ s.erase k, (1+v j * (-(v k)⁻¹))) =
        (∏ j ∈ s.erase k, (v k-v j))/((v k)^(s.card-1)) := by
      calc
        _ = ∏ j ∈ s.erase k, (v k-v j)/(v k) := by
          apply Finset.prod_congr rfl; intro j hj
          field_simp [hn k hk]
          ring
        _ = _ := by rw [Finset.prod_div_distrib, Finset.prod_const,
          Finset.card_erase_of_mem hk]
    rw [he]
    unfold residue
    have hden : (∏ j ∈ s.erase k, (v k-v j)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1
        ((hv hk (Finset.mem_erase.mp hj).2 h).symm))
    field_simp [hden, hn k hk]
  · intro i hi hik
    have hmem : k ∈ s.erase i := Finset.mem_erase.mpr ⟨Ne.symm hik,hk⟩
    have hz : 1+v k * (-(v k)⁻¹) =0 := by field_simp [hn k hk]; ring
    rw [Finset.prod_eq_zero hmem hz, mul_zero]
  · intro h; exact False.elim (h hk)

-- Next exact lemma: clearedResidue = 1, using Polynomial.eq_of_degrees_lt_of_eval_index_eq
-- on the nodes -1/v_i. Degree bound of each product <= card (erase i) and sum <= card s-1.

/-- Missing exponent set and geometric residue polynomial. Residues are
invariant under common positive scaling, so use unnormalized q^e nodes. -/
def gapSet (r j : ℕ) : Finset ℕ := (Finset.range (r+1)).erase j

theorem gapSet_card (r j : ℕ) (hj : j≤r) : (gapSet r j).card = r := by
  unfold gapSet
  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
  omega

def geomResidue (s : Finset ℕ) (q : ℝ) (i : ℕ) : ℝ :=
  residue s (fun e => q^e) i

def geomPolynomial (s : Finset ℕ) (q : ℝ) : ℝ[X] :=
  ∑ i ∈ s, C (geomResidue s q i) * X^i

theorem geomPolynomial_eval (s : Finset ℕ) (q z : ℝ) :
    (geomPolynomial s q).eval z = ∑ i ∈ s, geomResidue s q i * z^i := by
  simp [geomPolynomial, Polynomial.eval_finsetSum]

theorem geomPolynomial_coeff (s : Finset ℕ) (q : ℝ) (i : ℕ) :
    (geomPolynomial s q).coeff i = if i∈s then geomResidue s q i else 0 := by
  classical
  simp [geomPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite]

theorem geomPolynomial_at_one (s : Finset ℕ) (q : ℝ) (hq : 1<q)
    (hs : s.Nonempty) : (geomPolynomial s q).eval 1 = 1 := by
  rw [geomPolynomial_eval]
  simp only [one_pow, mul_one, geomResidue]
  exact lagrange_residue_sum s _ hs (pow_right_strictMono₀ hq).injective.injOn

theorem geomPolynomial_root (s : Finset ℕ) (q : ℝ) (hq : 1<q)
    (a : ℕ) (ha : 0<a) (har : a < s.card) :
    (geomPolynomial s q).eval ((q^a)⁻¹) = 0 := by
  rw [geomPolynomial_eval]
  have hq0 : q≠0 := by linarith
  have he (i : ℕ) :
      geomResidue s q i * ((q^a)⁻¹)^i =
        (q^i)^(s.card-1-a)/(∏ j ∈ s.erase i, (q^i-q^j)) := by
    unfold geomResidue residue
    have hpow : (q^a)^i=(q^i)^a := by rw [← pow_mul, ← pow_mul, mul_comm a i]
    rw [inv_pow,hpow]
    have hsplit : (q^i)^(s.card-1) = (q^i)^(s.card-1-a) * (q^i)^a := by
      rw [← pow_add]; congr; omega
    rw [hsplit]
    field_simp [pow_ne_zero _ hq0]
  simp_rw [he]
  exact lagrange_monomial_zero s _ (pow_right_strictMono₀ hq).injective.injOn _
    (by omega)

-- Next exact steps:
-- factor geomPolynomial (gapSet r j) q = C(c)*L*(X+C eta);
-- shift L(qz) recurrence to compute eta, reverse polynomial coefficient identity.

#print axioms lagrange_monomial_zero
#print axioms clearedResidue_at_node
#print axioms geomPolynomial_root
end
end C19
