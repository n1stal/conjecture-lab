module
public import PartialFractions

@[expose] public section
namespace C19
noncomputable section
open Finset Polynomial
open scoped BigOperators Polynomial
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 500000

def rootFactors (r : ℕ) (q z : ℝ) : ℝ :=
  ∏ a ∈ Finset.range r, (z-(q^(a+1))⁻¹)

def rootPoly (r : ℕ) (q : ℝ) : ℝ[X] :=
  ∏ a ∈ Finset.range r, (X-C ((q^(a+1))⁻¹))

theorem rootPoly_eval (r : ℕ) (q z : ℝ) :
    (rootPoly r q).eval z = rootFactors r q z := by
  rw [rootPoly,rootFactors,Polynomial.eval_prod]
  simp

theorem rootFactors_one_pos (r : ℕ) (q : ℝ) (hq : 1<q) :
    0 < rootFactors r q 1 := by
  unfold rootFactors
  apply Finset.prod_pos
  intro a ha
  have hq' : 1<q^(a+1) := by simpa using (pow_lt_pow_right₀ hq (by omega : (0:ℕ)<a+1))
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hq')

theorem rootFactors_zero_at (r a : ℕ) (q : ℝ) (ha : 0<a) (har : a≤r) :
    rootFactors r q ((q^a)⁻¹)=0 := by
  unfold rootFactors
  have hm : a-1 ∈ Finset.range r := Finset.mem_range.mpr (by omega)
  apply Finset.prod_eq_zero hm
  rw [show a-1+1=a by omega,sub_self]

theorem geomPolynomial_natDegree_le (s : Finset ℕ) (r : ℕ) (q : ℝ)
    (hs : ∀ i∈s, i≤r) : (geomPolynomial s q).natDegree ≤ r := by
  unfold geomPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  exact (Polynomial.natDegree_C_mul_le _ _).trans (by simpa using hs i hi)

theorem rootPoly_natDegree_le (r : ℕ) (q : ℝ) : (rootPoly r q).natDegree≤r := by
  unfold rootPoly
  calc
    _ ≤ ∑ a ∈ Finset.range r, (X-C ((q^(a+1))⁻¹):ℝ[X]).natDegree :=
      Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _a ∈ Finset.range r, 1 := by
      apply Finset.sum_le_sum
      intro a _
      simp
    _ = r := by simp

theorem full_geom_poly (r : ℕ) (q : ℝ) (hq : 1<q) :
    geomPolynomial (Finset.range (r+1)) q =
      C ((rootFactors r q 1)⁻¹)*rootPoly r q := by
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq (Finset.range (r+1))
    (v:=fun a : ℕ => (q^a)⁻¹)
  · intro i hi j hj he
    exact (pow_right_strictMono₀ hq).injective (by simpa using he)
  · refine Polynomial.degree_le_natDegree.trans_lt ?_
    rw [Finset.card_range]
    exact_mod_cast (show (geomPolynomial (Finset.range (r+1)) q).natDegree<r+1 from
      lt_of_le_of_lt (geomPolynomial_natDegree_le _ r q (fun i hi => by
        have := Finset.mem_range.mp hi; omega)) (by omega))
  · refine Polynomial.degree_le_natDegree.trans_lt ?_
    rw [Finset.card_range]
    exact_mod_cast (show (C ((rootFactors r q 1)⁻¹)*rootPoly r q).natDegree<r+1 from
      lt_of_le_of_lt ((Polynomial.natDegree_C_mul_le _ _).trans (rootPoly_natDegree_le r q)) (by omega))
  · intro a ha
    rw [Polynomial.eval_mul,Polynomial.eval_C,rootPoly_eval]
    by_cases haz : a=0
    · subst a
      simp only [pow_zero,inv_one]
      rw [geomPolynomial_at_one _ _ hq (Finset.nonempty_range_add_one)]
      exact (inv_mul_cancel₀ (rootFactors_one_pos r q hq).ne').symm
    · have hp : 0<a := Nat.pos_of_ne_zero haz
      have hle : a≤r := by have := Finset.mem_range.mp ha; omega
      rw [geomPolynomial_root _ _ hq a hp (by simpa using Finset.mem_range.mp ha),
        rootFactors_zero_at r a q hp hle,mul_zero]

theorem full_geom_eval (r : ℕ) (q : ℝ) (hq : 1<q) (z : ℝ) :
    (geomPolynomial (Finset.range (r+1)) q).eval z =
      (rootFactors r q 1)⁻¹ * rootFactors r q z := by
  rw [full_geom_poly r q hq,Polynomial.eval_mul,Polynomial.eval_C,rootPoly_eval]

theorem geom_erase_eval (r j : ℕ) (hj : j≤r) (q : ℝ) (hq : 1<q) (z : ℝ) :
    (geomPolynomial (gapSet r j) q).eval z =
      (geomPolynomial (Finset.range (r+1)) q).eval z -
       q^j*(geomPolynomial (Finset.range (r+1)) q).eval (z/q) := by
  simp only [geomPolynomial_eval]
  unfold gapSet
  let s := Finset.range (r+1)
  have hj' : j∈s := Finset.mem_range.mpr (by omega)
  have hq0 : q≠0 := by linarith
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  have hzero : geomResidue s q j*z^j-q^j*(geomResidue s q j*(z/q)^j)=0 := by
    rw [div_pow]
    field_simp [pow_ne_zero _ hq0]
    ring
  rw [← Finset.sum_erase_add s (fun i => geomResidue s q i*z^i-q^j*(geomResidue s q i*(z/q)^i)) hj',hzero,add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_erase.mp hi
  unfold geomResidue
  rw [residue_erase s (fun e => q^e) i j hi'.2 hj' hi'.1
    (pow_ne_zero _ hq0) (pow_right_strictMono₀ hq).injective.injOn,div_pow]
  ring

theorem rootFactors_succ (r : ℕ) (q z : ℝ) :
    rootFactors (r+1) q z = rootFactors r q z*(z-(q^(r+1))⁻¹) := by
  exact Finset.prod_range_succ _ _

theorem rootFactors_shift (r : ℕ) (q : ℝ) (hq : q≠0) (z : ℝ) :
    rootFactors (r+1) q (z/q) =
      (q^(r+1))⁻¹*(z-1)*rootFactors r q z := by
  induction r with
  | zero =>
    simp [rootFactors]
    field_simp
  | succ r ih =>
    rw [rootFactors_succ,ih,rootFactors_succ r q z]
    have h1 : z/q-(q^(r+1+1))⁻¹=q⁻¹*(z-(q^(r+1))⁻¹) := by
      rw [pow_succ q (r+1)]
      field_simp [pow_ne_zero _ hq]
    rw [h1,pow_succ q (r+1)]
    ring

theorem geom_gap_factor (r j : ℕ) (hr : 0<r) (hj : j<r)
    (q : ℝ) (hq : 1<q) (z : ℝ) :
    (geomPolynomial (gapSet r j) q).eval z =
      (rootFactors r q 1)⁻¹ * rootFactors (r-1) q z *
        ((1-q^j/(q^r))*z+(q^j-1)/(q^r)) := by
  have hq0 : q≠0 := by linarith
  rw [geom_erase_eval r j hj.le q hq,full_geom_eval r q hq,full_geom_eval r q hq]
  have h1 : rootFactors r q z =
      rootFactors (r-1) q z*(z-(q^r)⁻¹) := by
    have he := rootFactors_succ (r-1) q z
    rwa [show r-1+1=r by omega] at he
  have h2 : rootFactors r q (z/q) =
      (q^r)⁻¹*(z-1)*rootFactors (r-1) q z := by
    have he := rootFactors_shift (r-1) q hq0 z
    rwa [show r-1+1=r by omega] at he
  rw [h1,h2]
  ring

#print axioms full_geom_eval
#print axioms geom_gap_factor
end
end C19
