module
public import UniCesaroBase
public import UniCesaroDeterminantAverage
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.RingTheory.Polynomial.Chebyshev

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.Uniform
open Finset Matrix Polynomial
open scoped BigOperators Matrix Classical Polynomial

/-- Rows in the discrete moment matrix. -/
def chebMomentRows (n M : ℕ) : Fin n→Fin M→Fin n→ℝ :=
  fun _ b k=>Real.cos ((k.val:ℝ)*chebAngle b)

abbrev tupleChebMatrix {n M : ℕ} (σ : Fin n→Fin M) :=
  sampleRowMatrix (chebMomentRows n M) σ

abbrev meanChebMatrix {n M : ℕ} (q : Fin n→Fin M→ℝ) :=
  avgRowMatrix q (chebMomentRows n M)

def tupleChebCoeffs {n M : ℕ} (σ : Fin n→Fin M)
    (f : Fin M→ℝ) (k : Fin n) : ℝ :=
  Matrix.cramer (tupleChebMatrix σ) (fun i=>f (σ i)) k/(tupleChebMatrix σ).det

/-- One fixed orientation compensates for the decreasing cosine nodes. -/
def detOrientation (n : ℕ) : ℝ :=
  ∏ i : Fin n,∏ j ∈ Finset.Ioi i,(-1:ℝ)

theorem detOrientation_ne (n : ℕ) : detOrientation n≠0 := by
  unfold detOrientation
  exact Finset.prod_ne_zero_iff.mpr (fun i _=>Finset.prod_ne_zero_iff.mpr
    (fun j _=>by norm_num))

private theorem detOrientation_vandermonde_pos {n : ℕ} (v : Fin n→ℝ)
    (hv : StrictAnti v) :
    0<detOrientation n*(Matrix.vandermonde v).det := by
  rw [detOrientation,Matrix.det_vandermonde,←Finset.prod_mul_distrib]
  apply Finset.prod_pos
  intro i _
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_pos
  intro j hj
  have hh := hv (Finset.mem_Ioi.mp hj)
  linarith

private def chebCoefficientMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j=>(chebPoly j.val).coeff i.val)

theorem chebPoly_natDegree (k : ℕ) : (chebPoly k).natDegree=k := by
  simp [chebPoly,Polynomial.Chebyshev.natDegree_T]

private theorem chebCoefficientMatrix_det_pos (n : ℕ) :
    0<(chebCoefficientMatrix n).det := by
  unfold chebCoefficientMatrix
  rw [Matrix.det_of_isUpperTriangular
    (Matrix.matrixOfPolynomials_isUpperTriangular (fun j : Fin n=>chebPoly j.val)
      (fun j=>(chebPoly_natDegree j.val).le))]
  apply Finset.prod_pos
  intro i _
  change 0<(chebPoly i.val).coeff i.val
  have h : (chebPoly i.val).coeff i.val=(chebPoly i.val).leadingCoeff := by
    rw [Polynomial.leadingCoeff,chebPoly_natDegree]
  rw [h,chebPoly,Polynomial.Chebyshev.leadingCoeff_T]
  positivity

private theorem poolCos_strictAnti (M : ℕ) :
    StrictAnti (fun b : Fin M=>Real.cos (chebAngle b)) := by
  intro i j hij
  have hM : 0<(M:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hcast : (i.val:ℝ)<(j.val:ℝ) := by exact_mod_cast hij
  have hang : chebAngle i<chebAngle j := by
    unfold chebAngle
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (by linarith) Real.pi_pos) hM
  exact Real.strictAntiOn_cos
    ⟨(chebAngle_pos i).le,(chebAngle_lt_pi i).le⟩
    ⟨(chebAngle_pos j).le,(chebAngle_lt_pi j).le⟩ hang

theorem oriented_tupleDet_pos {n M : ℕ} (σ : Fin n→Fin M)
    (hσ : StrictMono σ) : 0<detOrientation n*(tupleChebMatrix σ).det := by
  let v : Fin n→ℝ := fun i=>Real.cos (chebAngle (σ i))
  have hv : StrictAnti v := fun i j hij=>poolCos_strictAnti M (hσ hij)
  have hm : tupleChebMatrix σ =
      Matrix.of (fun i j=>(chebPoly j.val).eval (v i)) := by
    ext i j
    exact (chebPoly_eval_cos j.val (chebAngle (σ i))).symm
  have hfactor : tupleChebMatrix σ = Matrix.vandermonde v * chebCoefficientMatrix n := by
    rw [hm]
    exact Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials v
      (fun j=>chebPoly j.val) (fun j=>(chebPoly_natDegree j.val).le)
  rw [hfactor,Matrix.det_mul,←mul_assoc]
  exact mul_pos (detOrientation_vandermonde_pos v hv) (chebCoefficientMatrix_det_pos n)

theorem tupleChebDet_ne {n M : ℕ} (σ : Fin n→Fin M)
    (hσ : StrictMono σ) : (tupleChebMatrix σ).det≠0 := by
  intro h
  have hp := oriented_tupleDet_pos σ hσ
  rw [h,mul_zero] at hp
  exact (lt_irrefl 0) hp

theorem tupleChebCoeffs_equation {n M : ℕ} (σ : Fin n→Fin M)
    (f : Fin M→ℝ) (hσ : StrictMono σ) (i : Fin n) :
    ∑ k,(chebPoly k.val).eval (Real.cos (chebAngle (σ i)))*
      tupleChebCoeffs σ f k = f (σ i) := by
  simpa only [tupleChebCoeffs,chebPoly_eval_cos,tupleChebMatrix,sampleRowMatrix,
    chebMomentRows] using normalized_cramer_equation (tupleChebMatrix σ)
      (fun i=>f (σ i)) (tupleChebDet_ne σ hσ) i

/-- Actual atom polynomials represent the sampled interpolation evaluation,
including when a coefficient is grouped by common-pool atom. -/
theorem tupleValue_eq_actual {n M : ℕ} (σ : Fin n→Fin M)
    (f : Fin M→ℝ) (x : ℝ) :
    (∑ b,f b*(tupleAtomPoly σ b).eval x) =
      ∑ i,f (σ i)*(cardPoly (tupleRow σ) i).eval x := by
  unfold tupleAtomPoly
  simp only [Polynomial.eval_finsetSum,Finset.sum_filter,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (σ i)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- The actual Lagrange polynomial equals the Chebyshev expansion of the
normalized Cramer vector for every valid sampled row. -/
theorem tupleValue_cheb {n M : ℕ} (σ : Fin n→Fin M) (hσ : StrictMono σ)
    (f : Fin M→ℝ) (x : ℝ) :
    (∑ b,f b*(tupleAtomPoly σ b).eval x) =
      ∑ k,tupleChebCoeffs σ f k*(chebPoly k.val).eval x := by
  rw [tupleValue_eq_actual]
  by_cases hn:n=0
  · subst n
    simp
  let p : ℝ[X] := ∑ k:Fin n,Polynomial.C (tupleChebCoeffs σ f k)*chebPoly k.val
  have heval (y : ℝ) : p.eval y =
      ∑ k,tupleChebCoeffs σ f k*(chebPoly k.val).eval y := by
    simp [p,Polynomial.eval_finsetSum,Polynomial.eval_mul]
  have hp : p.natDegree≤n-1 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((chebPoly_natDegree i.val).le.trans (by omega))
  have hpd : p.degree < (↑((Finset.univ : Finset (Fin n)).card):WithBot ℕ) := by
    simp only [Finset.card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast
      (show p.natDegree<n by omega))
  have hiv : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      p.eval (node (tupleRow σ) i)=f (σ i) := by
    intro i _
    rw [heval,node,tupleRow_apply σ hσ.injective i]
    change (∑ k,tupleChebCoeffs σ f k*(chebPoly k.val).eval
      (Real.cos (chebAngle (σ i))))=f (σ i)
    simp_rw [mul_comm (tupleChebCoeffs σ f _)]
    exact tupleChebCoeffs_equation σ f hσ i
  have hi := Lagrange.eq_interpolate_of_eval_eq
    (s:=Finset.univ) (v:=node (tupleRow σ)) (f:=p)
    (r:=fun i=>f (σ i)) (node_inj (tupleRow σ)).injOn hpd hiv
  rw [←heval,hi,Lagrange.interpolate_apply,Polynomial.eval_finsetSum]
  simp [cardPoly,Polynomial.eval_mul]

#print axioms oriented_tupleDet_pos
#print axioms tupleValue_cheb
end Erdos1991Cesaro.Uniform
