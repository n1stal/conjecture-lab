module
public import BlockSpecialization
public import Mathlib.Algebra.MvPolynomial.Degrees
@[expose] public section
namespace PureMulti
open Matrix MvPolynomial Finset
noncomputable section
set_option linter.unusedSectionVars false
variable {K E J B R:Type*} [Field K] [Fintype E] [Fintype J] [Fintype B] [Fintype R]

theorem polyBlock_degree (A:E→Matrix R B K)(Y:Matrix E J K)(i:R)(jb:J×B) :
    (polyBlock A Y i jb).totalDegree≤1 := by
  unfold polyBlock
  apply MvPolynomial.totalDegree_finsetSum_le
  intro e _
  calc
    _ ≤ (C (A e i jb.2) * X e : MvPolynomial E K).totalDegree + (C (Y e jb.1) : MvPolynomial E K).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ ((C (A e i jb.2) : MvPolynomial E K).totalDegree + (X e : MvPolynomial E K).totalDegree) + (C (Y e jb.1) : MvPolynomial E K).totalDegree := Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _
    _ = 1 := by rw [totalDegree_C,totalDegree_C,totalDegree_X]

theorem det_degree_of_linear {s:ℕ} (A:Matrix (Fin s) (Fin s) (MvPolynomial E K))
    (h:∀ i j,(A i j).totalDegree≤1) : A.det.totalDegree≤s := by
  rw [Matrix.det_apply']
  apply MvPolynomial.totalDegree_finsetSum_le
  intro σ _
  calc
    _ ≤ _ := MvPolynomial.totalDegree_mul _ _
    _ ≤ 0+∑i:Fin s,(A (σ i) i).totalDegree := by
      apply Nat.add_le_add
      · change ((↑(Equiv.Perm.sign σ):ℤ):MvPolynomial E K).totalDegree≤0
        rw [←map_intCast (C : K →+* MvPolynomial E K),totalDegree_C]
      · exact MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ s := by
      simp only [zero_add]
      exact (Finset.sum_le_sum fun i _=>h (σ i) i).trans (by simp)

theorem block_minor_degree {s:ℕ} (A:E→Matrix R B K)(Y:Matrix E J K)(r:Fin s→R)(c:Fin s→J×B):
    ((polyBlock A Y).submatrix r c).det.totalDegree≤s := by
  apply det_degree_of_linear
  intro i j
  exact polyBlock_degree A Y (r i) (c j)

#print axioms block_minor_degree
end
end PureMulti
