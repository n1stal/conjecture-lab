module
public import RootSumPaired

@[expose] public section
noncomputable section
namespace Erdos1976RootSum
open Real

/-- The geometric kernel at a unit vector, after scalar radial contraction. -/
theorem norm_contracted_pair (a b : ℝ) (u v : ℂ) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    ‖u-v‖^2+regU a b =
      exp (a+b)*‖1-((exp (-a):ℂ)*u)*star ((exp (-b):ℂ)*v)‖^2 := by
  let q := exp (-(a+b))
  let w := u*star v
  have hw : ‖w‖=1 := by simp [w,Complex.star_def,norm_mul,hu,hv]
  have hvstar : star v*v=1 := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hv]
    norm_num
  have hv' : (1-w)*v=v-u := by
    change (1-u*star v)*v=v-u
    calc
      _=v-u*(star v*v) := by ring
      _=_ := by rw [hvstar,mul_one]
  have hnorm : ‖1-w‖=‖u-v‖ := by
    have h := congrArg (fun z:ℂ=>‖z‖) hv'
    rw [norm_mul,hv,mul_one,norm_sub_rev v u] at h
    exact h
  have hkernel :
      1-((exp (-a):ℂ)*u)*star ((exp (-b):ℂ)*v)=1-(q:ℂ)*w := by
    change 1-((exp (-a):ℂ)*u)*star ((exp (-b):ℂ)*v)=1-(exp (-(a+b)):ℂ)*(u*star v)
    rw [star_mul,show star (↑(exp (-b)):ℂ)=↑(exp (-b)) by exact Complex.conj_ofReal _]
    have h := Real.exp_add (-a) (-b)
    rw [show -a+(-b)=-(a+b) by ring] at h
    rw [h,Complex.ofReal_mul]
    ring
  have h := scaled_norm_sq 1 q (1:ℂ) w (by simp) hw
  norm_num at h
  rw [hnorm] at h
  rw [hkernel,h]
  have he : exp (a+b)*q=1 := by
    dsimp [q]
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hq : 1-q = 2*exp (-(a+b)/2)*sinh ((a+b)/2) := by
    have h := one_sub_exp_neg_two_mul ((a+b)/2)
    rw [show -2*((a+b)/2)=-(a+b) by ring,
      show -((a+b)/2)=-(a+b)/2 by ring] at h
    exact h
  have he2 : exp (a+b)*(1-q)^2=regU a b := by
    rw [hq]
    have he' : exp (-(a+b)/2)^2=q := by
      dsimp [q]
      rw [pow_two,←Real.exp_add]
      congr 1 <;> ring
    calc
      _=4*(exp (a+b)*exp (-(a+b)/2)^2)*sinh ((a+b)/2)^2 := by ring
      _=_ := by rw [he',he,mul_one]; rfl
  calc
    _ = ‖u-v‖^2+exp (a+b)*(1-q)^2 := by rw [he2]
    _ = exp (a+b)*((1-q)^2+q*‖u-v‖^2) := by
      rw [mul_add,←mul_assoc,he,one_mul]
      ring

theorem kernel_diagonal (z : ℂ) (hz : ‖z‖<1) :
    ‖1-z*star z‖=1-‖z‖^2 := by
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,←Complex.ofReal_one,
    ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  nlinarith [mul_nonneg (norm_nonneg z) (show 0≤1-‖z‖ by linarith)]

theorem kernel_symm (z w : ℂ) :
    ‖1-z*star w‖=‖1-w*star z‖ := by
  rw [←Complex.norm_conj (1-z*star w)]
  simp [Complex.star_def,mul_comm]

end Erdos1976RootSum
