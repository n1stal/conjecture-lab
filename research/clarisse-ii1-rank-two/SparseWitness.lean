module
public import SparseStates

@[expose] public section
open Matrix
open scoped ComplexConjugate BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PPTBoundary
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def prodKet (x : I → ℂ) (y : J → ℂ) (p : I×J) : ℂ := x p.1 * y p.2
def prodRay (x : I → ℂ) (y : J → ℂ) : Matrix (I×J) (I×J) ℂ :=
  vecMulVec (prodKet x y) (star (prodKet x y))

/-- The standard unnormalized bipartite separable cone: finite positive sums of
projectors onto arbitrary complex product vectors; zero vectors allowed. -/
def Separable (X : Matrix (I×J) (I×J) ℂ) : Prop :=
  ∃ (N : ℕ) (w : Fin N → ℝ) (x : Fin N → I → ℂ) (y : Fin N → J → ℂ),
    (∀ i, 0 ≤ w i) ∧ X= ∑ i, w i • prodRay (x i) (y i)

/-- Real pairing with the explicit sparse Hermitian entanglement witness
on a Hermitian input. -/
def test (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) (t : ℝ) (X : Matrix (I×J) (I×J) ℂ) : ℝ :=
  (X (key a b 0 0) (key a b 0 0)).re +
  t^2 * ((X (key a b 1 1) (key a b 1 1)).re + (X (key a b 1 2) (key a b 1 2)).re +
    (X (key a b 2 1) (key a b 2 1)).re + (X (key a b 2 2) (key a b 2 2)).re) +
  2*t * ((X (key a b 0 0) (key a b 1 1)).re + (X (key a b 0 2) (key a b 2 0)).re)

theorem ray_diag (x : I → ℂ) (y : J → ℂ) (p : I×J) :
    ((prodRay x y) p p).re = (‖x p.1‖ * ‖y p.2‖)^2 := by
  change ((x p.1*y p.2)*conj (x p.1*y p.2)).re=_
  rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,norm_mul]

theorem ray_cross (x : I → ℂ) (y : J → ℂ) (p q : I×J) :
    -((‖x p.1‖ * ‖y p.2‖)*(‖x q.1‖*‖y q.2‖)) ≤ ((prodRay x y) p q).re := by
  have h := (abs_le.mp (Complex.abs_re_le_norm ((prodRay x y) p q))).1
  change -‖(x p.1*y p.2)*conj (x q.1*y q.2)‖ ≤ _ at h
  simpa [norm_mul] using h

theorem test_prod_nonneg (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) {t : ℝ} (ht : 0 ≤ t)
    (x : I → ℂ) (y : J → ℂ) : 0 ≤ test a b t (prodRay x y) := by
  let u := fun i => ‖x (a i)‖
  let v := fun j => ‖y (b j)‖
  have h1 := ray_cross x y (key a b 0 0) (key a b 1 1)
  have h2 := ray_cross x y (key a b 0 2) (key a b 2 0)
  have hb : -(u 0*v 0)*(u 1*v 1+u 2*v 2) ≤
      ((prodRay x y) (key a b 0 0) (key a b 1 1)).re +
      ((prodRay x y) (key a b 0 2) (key a b 2 0)).re := by
    change -(u 0*v 0*(u 1*v 1)) ≤ _ at h1
    change -(u 0*v 2*(u 2*v 0)) ≤ _ at h2
    linarith
  have hm := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*t by positivity)
  unfold test; simp only [ray_diag]
  change 0 ≤ (u 0*v 0)^2 + t^2 *
    ((u 1*v 1)^2+(u 1*v 2)^2+(u 2*v 1)^2+(u 2*v 2)^2)+_
  nlinarith only [hm,sq_nonneg (u 0*v 0-t*(u 1*v 1+u 2*v 2)),
    sq_nonneg (t*(u 1*v 2-u 2*v 1))]

theorem test_add (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) (t : ℝ)
    (X Y : Matrix (I×J) (I×J) ℂ) :
    test a b t (X+Y) = test a b t X + test a b t Y := by simp [test]; ring

theorem test_smul (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) (t r : ℝ) (X : Matrix (I×J) (I×J) ℂ) :
    test a b t (r • X) = r * test a b t X := by simp [test]; ring

theorem test_nonneg_of_separable (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) {t : ℝ} (ht : 0 ≤ t)
    {X : Matrix (I×J) (I×J) ℂ} (h : Separable X) : 0 ≤ test a b t X := by
  obtain ⟨N,w,x,y,hw,rfl⟩ := h
  let L : Matrix (I×J) (I×J) ℂ →+ ℝ :=
    { toFun := test a b t, map_zero' := by simp [test], map_add' := test_add a b t }
  change 0 ≤ L (∑ i, w i • prodRay (x i) (y i))
  rw [map_sum]
  exact Finset.sum_nonneg (fun i _ => by
    change 0 ≤ test a b t (w i • _)
    rw [test_smul]
    exact mul_nonneg (hw i) (test_prod_nonneg a b ht _ _))

theorem test_raw (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) (t : ℝ) :
    test a b t (raw a b t) = -2*t^3 := by
  simp [test,raw,sym,Matrix.single_apply,diagR,key,Prod.ext_iff]
  rw [← Complex.ofReal_pow,Complex.ofReal_re]; ring

theorem raw_entangled (a : Fin 3 ↪ I) (b : Fin 3 ↪ J) {t : ℝ} (ht : 0 < t) :
    ¬ Separable (raw a b t) := by
  intro h; have hh := test_nonneg_of_separable a b ht.le h
  rw [test_raw] at hh; nlinarith [pow_pos ht 3]

#print axioms raw_entangled
end
end PPTBoundary
