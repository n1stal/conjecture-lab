module
public import GeometricFull
public import FactorizedSpectra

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
set_option maxHeartbeats 600000

theorem powerTotal_pos (s : Finset ℕ) (q : ℝ) (hq:0 < q) (hs:s.Nonempty) :
    0 < powerTotal s q := by
  unfold powerTotal
  exact Finset.sum_pos (fun i _ => pow_pos hq _) hs

def geomScale (r j : ℕ) (q : ℝ) : ℝ :=
  (rootFactors r q 1)⁻¹ * (1-q^j/q^r)

theorem geomScale_pos (r j : ℕ) (hj:j<r) (q : ℝ) (hq:1 < q) :
    0 < geomScale r j q := by
  unfold geomScale
  apply mul_pos (inv_pos.mpr (rootFactors_one_pos r q hq))
  apply sub_pos.mpr
  exact (div_lt_one (pow_pos (by linarith) _)).mpr (pow_lt_pow_right₀ hq hj)

theorem factor_two (L:ℕ) (hL:0 < L) (q z:ℝ) (hq:1 < q) :
    (geomPolynomial (gapSet (4*L) (2*L)) q).eval z =
      geomScale (4*L) (2*L) q * rootFactors (4*L-1) q z *
         (z+(q^L)⁻¹^2) := by
  rw [geom_gap_factor _ _ (by omega) (by omega) _ hq]
  unfold geomScale
  have h0 : q^L≠0 := pow_ne_zero _ (by linarith)
  have he (n:ℕ) : q^(n*L)=(q^L)^n := by rw [Nat.mul_comm,pow_mul]
  rw [he 4,he 2]
  generalize hx : q^L=x at *
  field_simp [h0]
  try ring

theorem factor_three (L:ℕ) (hL:0 < L) (q z:ℝ) (hq:1 < q) :
    (geomPolynomial (gapSet (4*L) (3*L)) q).eval z =
      geomScale (4*L) (3*L) q * rootFactors (4*L-1) q z *
         (z+(1+q^L+(q^L)^2)/(q^L)^3) := by
  rw [geom_gap_factor _ _ (by omega) (by omega) _ hq]
  unfold geomScale
  have h0 : q^L≠0 := pow_ne_zero _ (by linarith)
  have he (n:ℕ) : q^(n*L)=(q^L)^n := by rw [Nat.mul_comm,pow_mul]
  rw [he 4,he 3]
  generalize hx : q^L=x at *
  field_simp [h0]
  try ring

/-- Coefficients at nonnegative index k encode common log-ratios q^(k-r).
This is a finite ordinary polynomial, not a truncated experimental proxy. -/
def diffPoly (s : Finset ℕ) (r : ℕ) (q : ℝ) : ℝ[X] :=
  ∑ e ∈ s, ∑ f ∈ s,
    C (geomResidue s q e*geomResidue s q f*q^f/powerTotal s q) * X^(e+(r-f))

def diffCoeff (s:Finset ℕ) (r k:ℕ) (q:ℝ) : ℝ :=
  ∑ e∈s, ∑ f∈s, if e+(r-f)=k then
    geomResidue s q e*geomResidue s q f*q^f/powerTotal s q else 0

theorem diffPoly_coeff (s:Finset ℕ) (r k:ℕ) (q:ℝ) :
    (diffPoly s r q).coeff k=diffCoeff s r k q := by
  unfold diffPoly diffCoeff
  simp [Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,mul_ite,eq_comm]

theorem diffPoly_degree (s:Finset ℕ) (r:ℕ) (q:ℝ) (hs:∀e∈s,e ≤ r) :
    (diffPoly s r q).natDegree ≤ 2*r := by
  unfold diffPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro f hf
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  simp only [Polynomial.natDegree_X_pow]
  have := hs e he
  omega

theorem diffPoly_eval (s:Finset ℕ) (r:ℕ) (q z:ℝ) (hz:z≠0)
    (hs:∀e∈s,e ≤ r) :
    (diffPoly s r q).eval z =
      z^r*(geomPolynomial s q).eval z*(geomPolynomial s q).eval (q/z)/powerTotal s q := by
  simp only [diffPoly,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X,geomPolynomial_eval,div_eq_mul_inv]
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.sum_congr rfl
  intro f hf
  have hsplit : z^r=z^(r-f)*z^f := by rw [← pow_add,Nat.sub_add_cancel (hs f hf)]
  rw [pow_add,mul_pow,inv_pow,hsplit]
  field_simp [pow_ne_zero _ hz]
  <;> ring

theorem line_flip (u v q z:ℝ) (hv:v≠0) (hz:z≠0) (h:u*v=q) :
    (z+u)*(q/z+u) = u/v*((z+v)*(q/z+v)) := by
  rw [←h]
  field_simp
  ring

def flipConst (L:ℕ) (q:ℝ) : ℝ :=
  let x := q^L
  (geomScale (4*L) (2*L) q)^2 * (x⁻¹^2) / powerTotal (gapSet (4*L) (2*L)) q /
    ((geomScale (4*L) (3*L) q)^2 * ((1+x+x^2)/x^3) / powerTotal (gapSet (4*L) (3*L)) q)

theorem gap_nonempty (r j:ℕ) (hr:0 < r) (hj:j ≤ r) : (gapSet r j).Nonempty := by
  rw [← Finset.card_pos,gapSet_card r j hj]
  exact hr

theorem gap_bound (r j:ℕ) : ∀e∈gapSet r j,e ≤ r := by
  intro e he
  unfold gapSet at he
  have := Finset.mem_range.mp (Finset.mem_of_mem_erase he)
  omega

theorem flipConst_pos (L:ℕ) (hL:0 < L) (q:ℝ) (hq:1 < q) : 0 < flipConst L q := by
  have hq0 : 0 < q := by linarith
  have h2 := geomScale_pos (4*L) (2*L) (by omega) q hq
  have h3 := geomScale_pos (4*L) (3*L) (by omega) q hq
  have hs2 := powerTotal_pos (gapSet (4*L) (2*L)) q hq0 (gap_nonempty _ _ (by omega) (by omega))
  have hs3 := powerTotal_pos (gapSet (4*L) (3*L)) q hq0 (gap_nonempty _ _ (by omega) (by omega))
  unfold flipConst
  positivity

theorem diff_eval_flip (L:ℕ) (hL:0 < L) (q z:ℝ) (hq:1 < q) (hz:z≠0)
    (hroot:q*(q^L)^5=1+q^L+(q^L)^2) :
    (diffPoly (gapSet (4*L) (2*L)) (4*L) q).eval z =
      flipConst L q * (diffPoly (gapSet (4*L) (3*L)) (4*L) q).eval z := by
  rw [diffPoly_eval _ _ _ _ hz (gap_bound _ _),diffPoly_eval _ _ _ _ hz (gap_bound _ _)]
  rw [factor_two L hL q z hq,factor_two L hL q (q/z) hq,
    factor_three L hL q z hq,factor_three L hL q (q/z) hq]
  let x:=q^L
  have hx:0 < x:=pow_pos (by linarith) _
  let u :ℝ:=x⁻¹^2
  let v :ℝ:=(1+x+x^2)/x^3
  have hu:0 < u:=by dsimp[u]; positivity
  have hv:0 < v:=by dsimp[v]; positivity
  have huv:u*v=q:=by
    dsimp[u,v]
    field_simp [hx.ne']
    nlinarith [hroot]
  have hf := line_flip u v q z hv.ne' hz huv
  have h2 := geomScale_pos (4*L) (2*L) (by omega) q hq
  have h3 := geomScale_pos (4*L) (3*L) (by omega) q hq
  have hs2 := powerTotal_pos (gapSet (4*L) (2*L)) q (by linarith) (gap_nonempty _ _ (by omega) (by omega))
  have hs3 := powerTotal_pos (gapSet (4*L) (3*L)) q (by linarith) (gap_nonempty _ _ (by omega) (by omega))
  unfold flipConst
  change z^(4*L)*(geomScale (4*L) (2*L) q * rootFactors (4*L-1) q z*(z+u))*
      (geomScale (4*L) (2*L) q*rootFactors (4*L-1) q (q/z)*(q/z+u))/
        powerTotal (gapSet (4*L) (2*L)) q =
    ((geomScale (4*L) (2*L) q)^2*u/powerTotal (gapSet (4*L) (2*L)) q /
      ((geomScale (4*L) (3*L) q)^2*v/powerTotal (gapSet (4*L) (3*L)) q)) *
      (z^(4*L)*(geomScale (4*L) (3*L) q * rootFactors (4*L-1) q z*(z+v))*
      (geomScale (4*L) (3*L) q*rootFactors (4*L-1) q (q/z)*(q/z+v))/
        powerTotal (gapSet (4*L) (3*L)) q)
  rw [show z^(4*L)*(geomScale (4*L) (2*L) q * rootFactors (4*L-1) q z*(z+u))*
      (geomScale (4*L) (2*L) q*rootFactors (4*L-1) q (q/z)*(q/z+u)) =
      z^(4*L)*(geomScale (4*L) (2*L) q)^2*rootFactors (4*L-1) q z*
        rootFactors (4*L-1) q (q/z)*((z+u)*(q/z+u)) by ring,hf]
  field_simp [h3.ne',hs2.ne',hs3.ne',hv.ne']
  <;> ring

theorem diff_poly_flip (L:ℕ) (hL:0 < L) (q:ℝ) (hq:1 < q)
    (hroot:q*(q^L)^5=1+q^L+(q^L)^2) :
    diffPoly (gapSet (4*L) (2*L)) (4*L) q =
      C (flipConst L q)*diffPoly (gapSet (4*L) (3*L)) (4*L) q := by
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq (Finset.range (2*(4*L)+1))
    (v:=fun a:ℕ=>q^a)
  · exact (pow_right_strictMono₀ hq).injective.injOn
  · refine Polynomial.degree_le_natDegree.trans_lt ?_
    rw [Finset.card_range]
    exact_mod_cast (lt_of_le_of_lt (diffPoly_degree _ _ _ (gap_bound _ _)) (Nat.lt_succ_self _))
  · refine Polynomial.degree_le_natDegree.trans_lt ?_
    rw [Finset.card_range]
    exact_mod_cast (lt_of_le_of_lt ((Polynomial.natDegree_C_mul_le _ _).trans (diffPoly_degree _ _ _ (gap_bound _ _))) (Nat.lt_succ_self _))
  · intro a ha
    rw [Polynomial.eval_mul,Polynomial.eval_C]
    exact diff_eval_flip L hL q _ hq (pow_ne_zero _ (by linarith)) hroot

theorem diff_coeff_flip (L:ℕ) (hL:0 < L) (q:ℝ) (hq:1 < q)
    (hroot:q*(q^L)^5=1+q^L+(q^L)^2) (k:ℕ) :
    diffCoeff (gapSet (4*L) (2*L)) (4*L) k q =
      flipConst L q*diffCoeff (gapSet (4*L) (3*L)) (4*L) k q := by
  have he := congrArg (fun P:ℝ[X]=>P.coeff k) (diff_poly_flip L hL q hq hroot)
  simpa [Polynomial.coeff_C_mul,diffPoly_coeff] using he

#print axioms diff_coeff_flip
end
end C19
