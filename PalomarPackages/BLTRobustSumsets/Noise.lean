module
public import Coupling
@[expose] public section

open scoped BigOperators
namespace RobustSumset

noncomputable def halfMean {d:ℕ}(f:Word 2 (d+1)→ℝ):Word 2 d→ℝ :=
  fun w=>(f (Fin.cons 0 w)+f (Fin.cons 1 w))/2

noncomputable def halfDiff {d:ℕ}(f:Word 2 (d+1)→ℝ):Word 2 d→ℝ :=
  fun w=>(f (Fin.cons 0 w)-f (Fin.cons 1 w))/2

noncomputable def variance (d:ℕ)(f:Word 2 d→ℝ):ℝ :=
  avg 2 d (fun w=>(f w)^2) - (avg 2 d f)^2

theorem variance_succ (d:ℕ)(f:Word 2 (d+1)→ℝ):
    variance (d+1) f = variance d (halfMean f) + avg 2 d (fun w=>(halfDiff f w)^2) := by
  rw [variance,variance,avg_two_succ d f,avg_two_succ d (fun w=>(f w)^2)]
  have he : (fun w : Word 2 d => (f (Fin.cons 0 w)^2+f (Fin.cons 1 w)^2)/2) =
      fun w=>(halfMean f w)^2+(halfDiff f w)^2 := by
    funext w
    unfold halfMean halfDiff
    ring
  rw [he,avg_add]
  change _ - (avg 2 d (halfMean f))^2 = _
  ring

theorem pair_succ (d:ℕ)(f g:Word 2 (d+1)→ℝ):
    pair (d+1) f g = pair d (halfMean f) (halfMean g) + (1/3:ℝ)*pair d (halfDiff f) (halfDiff g) := by
  unfold pair
  rw [joint_succ]
  let h00 : Word 2 d→Word 2 d→ℝ := fun x y=>f (Fin.cons 0 x)*g (Fin.cons 0 y)
  let h01 : Word 2 d→Word 2 d→ℝ := fun x y=>f (Fin.cons 0 x)*g (Fin.cons 1 y)
  let h10 : Word 2 d→Word 2 d→ℝ := fun x y=>f (Fin.cons 1 x)*g (Fin.cons 0 y)
  let h11 : Word 2 d→Word 2 d→ℝ := fun x y=>f (Fin.cons 1 x)*g (Fin.cons 1 y)
  change (2*joint d h00+joint d h01+joint d h10+2*joint d h11)/6 = _
  calc
    _ = joint d (fun x y=>(1/6:ℝ)*(2*h00 x y+h01 x y+h10 x y+2*h11 x y)) := by
      rw [joint_mul]
      simp only [joint_add,joint_mul]
      ring
    _ = joint d (fun x y=>halfMean f x * halfMean g y + (1/3:ℝ)*(halfDiff f x*halfDiff g y)) := by
      congr 1
      funext x y
      dsimp [h00,h01,h10,h11,halfMean,halfDiff]
      ring
    _ = _ := by rw [joint_add,joint_mul]

theorem pair_lower_squares (d:ℕ)(f g:Word 2 d→ℝ):
    -(avg 2 d (fun w=>(f w)^2)+avg 2 d (fun w=>(g w)^2))/2 ≤ pair d f g := by
  have hm := joint_mono d
      (fun x y => -(f x^2+g y^2)/2)
      (fun x y=>f x*g y) (fun x y=>by nlinarith [sq_nonneg (f x+g y)])
  have he : (fun x y => -(f x^2+g y^2)/2) =
      fun x y => (-1/2:ℝ)*(f x^2+g y^2) := by
    funext x y; ring
  rw [he,joint_mul,joint_add,joint_left,joint_right] at hm
  unfold pair
  linarith only [hm]

theorem noise_lower (d:ℕ)(f g:Word 2 d→ℝ):
    avg 2 d f * avg 2 d g - (variance d f+variance d g)/6 ≤ pair d f g := by
  induction d with
  | zero =>
      unfold pair joint variance
      simp only [avg_zero]
      have he₁ : mapWord leftBit (fun i:Fin 0=>Fin.elim0 i) = (fun i:Fin 0=>Fin.elim0 i) := Subsingleton.elim _ _
      have he₂ : mapWord rightBit (fun i:Fin 0=>Fin.elim0 i) = (fun i:Fin 0=>Fin.elim0 i) := Subsingleton.elim _ _
      rw [he₁,he₂]
      ring_nf
      exact le_refl _
  | succ d ih =>
      rw [pair_succ,variance_succ,variance_succ,avg_two_succ d f,avg_two_succ d g]
      change avg 2 d (halfMean f)*avg 2 d (halfMean g)-_≤_
      have h1:=ih (halfMean f) (halfMean g)
      have h2:=pair_lower_squares d (halfDiff f) (halfDiff g)
      linarith only [h1,h2]

end RobustSumset
