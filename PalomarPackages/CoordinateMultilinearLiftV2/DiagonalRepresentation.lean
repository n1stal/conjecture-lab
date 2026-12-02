module
public import DiagonalSpecialization
public import RecskiMinor
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.Matrix.Rank
@[expose] public section
namespace FulcherCoordinate
open Set Finset Matrix MvPolynomial
open scoped BigOperators
noncomputable section
universe u
variable {K:Type u} [Field K] {E:Type*} [Fintype E] [DecidableEq E]

/-- Diagonal scaling of the common summation index in a product of two row families. -/
def diagonalMatrix {R:Type*} [CommSemiring R] {r s:ℕ}
    (a:E→Fin r→R)(Y:E→Fin s→R)(t:E→R) : Matrix (Fin r) (Fin s) R :=
  fun i j=> ∑ e:E, a e i*t e*Y e j

def polyDiagonal {r s:ℕ}(a:E→Fin r→K)(Y:E→Fin s→K) :
    Matrix (Fin r) (Fin s) (MvPolynomial E K) :=
  fun i j=> ∑e:E,C (a e i)*X e*C (Y e j)

omit [DecidableEq E] in
theorem polyDiagonal_eval {L:Type*}[Field L](φ:K→+*L)(t:E→L){r s:ℕ}
    (a:E→Fin r→K)(Y:E→Fin s→K) :
    (polyDiagonal a Y).map (eval₂Hom φ t) =
      diagonalMatrix (fun e i=>φ (a e i)) (fun e j=>φ (Y e j)) t := by
  ext i j
  change eval₂Hom φ t (∑e:E,C (a e i)*X e*C (Y e j)) = _
  simp [diagonalMatrix]

theorem diag_indicator_product {r s:ℕ} (a:E→Fin r→K)(Y:E→Fin s→K)
    (S:Finset E)(f:S→Fin r)(g:S→Fin s) :
    (diagonalMatrix a Y (fun e=>if e∈S then 1 else 0)).submatrix f g =
       (Matrix.of (fun e:S=>fun i:S=> a e.val (f i)))ᵀ *
         Matrix.of (fun e:S=>fun j:S=>Y e.val (g j)) := by
  classical
  ext i j
  simp only [Matrix.submatrix_apply,diagonalMatrix,Matrix.mul_apply,transpose_apply,Matrix.of_apply]
  calc
    _ = ∑ e:E, if e∈S then a e (f i)*Y e (g j) else 0 := by
      apply sum_congr rfl
      intro e _
      by_cases he:e∈S <;> simp [he]
    _ = ∑ e∈S,a e (f i)*Y e (g j) := by
      rw [←Finset.sum_filter (·∈S)]
      simp
    _ = _ := by
      exact Finset.sum_subtype S (fun e=>Iff.rfl) (fun e=>a e (f i)*Y e (g j))

theorem poly_minor_eval {L:Type*}[Field L](φ:K→+*L)(t:E→L){r s:ℕ}
    (a:E→Fin r→K)(Y:E→Fin s→K)(S:Finset E)(f:S→Fin r)(g:S→Fin s) :
    eval₂Hom φ t ((polyDiagonal a Y).submatrix f g).det =
      ((diagonalMatrix (fun e i=>φ (a e i)) (fun e j=>φ (Y e j)) t).submatrix f g).det := by
  rw [RingHom.map_det]
  congr 1
  rw [←polyDiagonal_eval φ t a Y]
  rfl

theorem poly_minor_ne_zero {r s:ℕ}(a:E→Fin r→K)(Y:E→Fin s→K)
    (S:Finset E)(f:S→Fin r)(g:S→Fin s)
    (ha:(Matrix.of (fun e:S=>fun i:S=>a e.val (f i))).det≠0)
    (hY:(Matrix.of (fun e:S=>fun j:S=>Y e.val (g j))).det≠0) :
    ((polyDiagonal a Y).submatrix f g).det≠0 := by
  intro hz
  let t:E→K:=fun e=>if e∈S then 1 else 0
  have he := congrArg (eval₂Hom (RingHom.id K) t) hz
  rw [map_zero,poly_minor_eval] at he
  change ((diagonalMatrix a Y t).submatrix f g).det = 0 at he
  rw [diag_indicator_product a Y S f g,Matrix.det_mul,Matrix.det_transpose] at he
  exact mul_ne_zero ha hY he

abbrev CommonIndex {r:ℕ} (a:E→Fin r→K)(s:ℕ) :=
  { ys : (E→Fin s→K) × Finset E //
    LinearIndependent K (fun e:ys.2=>a e.val) ∧
    LinearIndependent K (fun e:ys.2=>ys.1 e.val) }

omit [Fintype E] in
theorem commonMinor_exists {r s:ℕ}(a:E→Fin r→K)(i:CommonIndex a s) :
    ∃ f:i.val.2→Fin r, (Matrix.of (fun e:i.val.2=>fun j:i.val.2=>a e.val (f j))).det≠0 := by
  obtain ⟨f,_,h⟩:= (RecskiRank.independent_iff_square_minor (fun e:i.val.2=>a e.val)).mp i.property.1
  exact ⟨f,h⟩

omit [Fintype E] in
theorem commonMinor_exists_right {r s:ℕ}(a:E→Fin r→K)(i:CommonIndex a s) :
    ∃ g:i.val.2→Fin s, (Matrix.of (fun e:i.val.2=>fun j:i.val.2=>i.val.1 e.val (g j))).det≠0 := by
  obtain ⟨g,_,h⟩:= (RecskiRank.independent_iff_square_minor (fun e:i.val.2=>i.val.1 e.val)).mp i.property.2
  exact ⟨g,h⟩

/-- One family of nonzero diagonal weights over a finite extension simultaneously
realizes every common independent subset of two vector configurations, for all
matrices of the prescribed size in the finite base field. -/
theorem diagonal_specialization [Fintype K] {r:ℕ}(a:E→Fin r→K)(s:ℕ) :
    ∃ T:IntermediateField K (AlgebraicClosure K), FiniteDimensional K T ∧
      ∃ t:E→T, (∀e,t e≠0) ∧
      ∀ (Y:E→Fin s→K)(S:Finset E),
        LinearIndependent K (fun e:S=>a e.val) →
        LinearIndependent K (fun e:S=>Y e.val) →
        S.card≤(diagonalMatrix (fun e i=>algebraMap K T (a e i))
          (fun e j=>algebraMap K T (Y e j)) t).rank := by
  classical
  let I:=CommonIndex a s
  let : Fintype I:=Fintype.ofFinite I
  let f:(i:I)→i.val.2→Fin r := fun i=>Classical.choose (commonMinor_exists a i)
  let g:(i:I)→i.val.2→Fin s := fun i=>Classical.choose (commonMinor_exists_right a i)
  let P:I→MvPolynomial E K:=fun i=>((polyDiagonal a i.val.1).submatrix (f i) (g i)).det
  have hp:∀i,P i≠0 := by
    intro i
    exact poly_minor_ne_zero a i.val.1 i.val.2 (f i) (g i)
      (Classical.choose_spec (commonMinor_exists a i))
      (Classical.choose_spec (commonMinor_exists_right a i))
  obtain ⟨T,hT,t,ht,hP⟩:=simultaneous_nonvanishing P hp
  refine ⟨T,hT,t,ht,?_⟩
  intro Y S ha hY
  let i:I:=⟨(Y,S),ha,hY⟩
  have hd := hP i
  change eval₂Hom (algebraMap K T) t ((polyDiagonal a Y).submatrix (f i) (g i)).det≠0 at hd
  rw [poly_minor_eval (algebraMap K T) t a Y S (f i) (g i)] at hd
  let M:=diagonalMatrix (fun e i=>algebraMap K T (a e i))
    (fun e j=>algebraMap K T (Y e j)) t
  have hr : (M.submatrix (f i) (g i)).rank=Fintype.card S := Matrix.rank_of_det_ne_zero hd
  have hle := Matrix.rank_submatrix_le M (f i) (g i)
  rw [hr,Fintype.card_coe] at hle
  exact hle

#print axioms diagonal_specialization
end
end FulcherCoordinate
