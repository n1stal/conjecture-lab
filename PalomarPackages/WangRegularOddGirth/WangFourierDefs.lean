module
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
@[expose] public section
namespace WangRegular
def cycDist {g:ℕ} (i j:Fin g):ℕ :=
  min (i.val-j.val+(j.val-i.val)) (g-(i.val-j.val+(j.val-i.val)))
def coneProfile (m k:ℕ):ℝ := (-1:ℝ)^k * ((m-k:ℕ):ℝ)
noncomputable def phaseAngle (m:ℕ):ℝ := 2*Real.pi*(m:ℝ)/((2*m+1:ℕ):ℝ)
noncomputable def phase (m:ℕ)(i:Fin (2*m+1)):ℂ:=
  Complex.exp (Complex.I * (phaseAngle m:ℂ) * (i.val:ℂ))
noncomputable def A_g (m:ℕ):ℝ:=
  Real.sin ((m:ℝ)*Real.pi/(2*((2*m+1:ℕ):ℝ)))^2 / Real.sin (Real.pi/(2*((2*m+1:ℕ):ℝ)))^2
noncomputable def B_g (m:ℕ):ℝ:=
  2*((2*m+1:ℕ):ℝ)/Real.pi+2*Real.pi
theorem phase_norm (m:ℕ)(i:Fin (2*m+1)):‖phase m i‖=1:=by
  rw [phase,Complex.norm_exp]
  have H:(Complex.I * (phaseAngle m:ℂ) * (i.val:ℂ)).re=0:=by
    simp [Complex.mul_re,Complex.mul_im]
  rw [H,Real.exp_zero]
end WangRegular
