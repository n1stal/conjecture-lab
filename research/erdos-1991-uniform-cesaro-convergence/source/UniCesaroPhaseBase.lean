module
public import UniCesaroBase
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.Uniform
open Finset Set Real
open scoped BigOperators Classical
set_option maxHeartbeats 500000

def wrapIndex (x:ℝ):ℤ:=⌊(x+Real.pi)/(2*Real.pi)⌋

/-- The actual signed representative in the half-open interval [−π,π). -/
def wrapAngle (x:ℝ):ℝ:=x-2*Real.pi*(wrapIndex x:ℝ)

def phaseDist (x:ℝ):ℝ:=|wrapAngle x|

theorem wrapAngle_bounds (x:ℝ):
    -Real.pi≤wrapAngle x ∧ wrapAngle x<Real.pi:=by
  have hp:0<2*Real.pi:=by positivity
  have hl:=Int.floor_le ((x+Real.pi)/(2*Real.pi))
  have hu:=Int.lt_floor_add_one ((x+Real.pi)/(2*Real.pi))
  unfold wrapAngle wrapIndex
  constructor
  · have h: (⌊(x+Real.pi)/(2*Real.pi)⌋:ℝ)*(2*Real.pi)≤x+Real.pi:=
      (le_div_iff₀ hp).mp hl
    linarith
  · have h:= (div_lt_iff₀ hp).mp hu
    linarith

lemma phaseDist_nonneg (x:ℝ):0≤phaseDist x:=abs_nonneg _

lemma phaseDist_le_pi (x:ℝ):phaseDist x≤Real.pi:=by
  exact abs_le.mpr ⟨(wrapAngle_bounds x).1,(wrapAngle_bounds x).2.le⟩

def circlePhase (x:ℝ):ℂ:=Complex.exp (Complex.I*(x:ℂ))

lemma circlePhase_norm (x:ℝ):‖circlePhase x‖=1:=by
  exact Complex.norm_exp_I_mul_ofReal _

lemma circlePhase_add (x y:ℝ):circlePhase (x+y)=circlePhase x*circlePhase y:=by
  simp [circlePhase,Complex.ofReal_add,mul_add,Complex.exp_add]

lemma circlePhase_period (m:ℤ):circlePhase (2*Real.pi*(m:ℝ))=1:=by
  unfold circlePhase
  rw [show Complex.I*((2*Real.pi*(m:ℝ):ℝ):ℂ)=
      (m:ℂ)*(2*Real.pi*Complex.I) by push_cast;ring,
    Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]

lemma circlePhase_wrap (x:ℝ):circlePhase (wrapAngle x)=circlePhase x:=by
  have he:wrapAngle x+2*Real.pi*(wrapIndex x:ℝ)=x:=by unfold wrapAngle;ring
  have h:=circlePhase_add (wrapAngle x) (2*Real.pi*(wrapIndex x:ℝ))
  rw [he,circlePhase_period,mul_one] at h
  exact h.symm

lemma circlePhase_chord (x:ℝ):‖1-circlePhase x‖≥2/Real.pi*phaseDist x:=by
  rw [←circlePhase_wrap x,norm_sub_rev]
  unfold circlePhase
  rw [Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0≤(2:ℝ) by norm_num)]
  have habs:|wrapAngle x/2|≤Real.pi/2:=by
    rw [abs_div,abs_of_nonneg (show 0≤(2:ℝ) by norm_num)]
    exact div_le_div_of_nonneg_right (phaseDist_le_pi x) (by norm_num)
  have hs:=Real.mul_abs_le_abs_sin habs
  rw [abs_div,abs_of_nonneg (show 0≤(2:ℝ) by norm_num)] at hs
  unfold phaseDist
  linarith

/-- Wrapped midpoint grid points are still separated by one full grid
spacing, though the circular wrap may cyclically permute their order. -/
theorem wrapped_grid_separated {M:ℕ}(hM:0<M)(θ:ℝ)
    (i j:Fin (2*M))(hij:i≠j):
    Real.pi/(M:ℝ)≤
      |wrapAngle (θ-circleAngle i)-wrapAngle (θ-circleAngle j)|:=by
  let mi:=wrapIndex (θ-circleAngle i)
  let mj:=wrapIndex (θ-circleAngle j)
  let z:ℤ:=(j.val:ℤ)-(i.val:ℤ)+((2*M:ℕ):ℤ)*(mj-mi)
  have hi:(i.val:ℤ)<((2*M:ℕ):ℤ):=by exact_mod_cast i.isLt
  have hj:(j.val:ℤ)<((2*M:ℕ):ℤ):=by exact_mod_cast j.isLt
  have hi0:0≤(i.val:ℤ):=by positivity
  have hj0:0≤(j.val:ℤ):=by positivity
  have hm0:0≤((2*M:ℕ):ℤ):=by positivity
  have hz:z≠0:=by
    intro hz0
    by_cases hm:mi=mj
    · dsimp [z] at hz0
      rw [hm,sub_self,mul_zero,add_zero] at hz0
      exact hij (Fin.ext (by omega))
    · rcases lt_or_gt_of_ne hm with h|h
      · have h1:1≤mj-mi:=by omega
        have hm' := mul_le_mul_of_nonneg_left h1 hm0
        change (j.val:ℤ)-(i.val:ℤ)+((2*M:ℕ):ℤ)*(mj-mi)=0 at hz0
        push_cast at hi hj hm' hz0
        nlinarith
      · have h1:mj-mi≤-1:=by omega
        have hm' := mul_le_mul_of_nonneg_left h1 hm0
        change (j.val:ℤ)-(i.val:ℤ)+((2*M:ℕ):ℤ)*(mj-mi)=0 at hz0
        push_cast at hi hj hm' hz0
        nlinarith
  have he:wrapAngle (θ-circleAngle i)-wrapAngle (θ-circleAngle j)=
      (z:ℝ)*(Real.pi/(M:ℝ)):=by
    change (θ-circleAngle i-2*Real.pi*(mi:ℝ))-
      (θ-circleAngle j-2*Real.pi*(mj:ℝ))=(z:ℝ)*(Real.pi/(M:ℝ))
    unfold circleAngle
    dsimp only [z]
    push_cast
    have hne:(M:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt hM)
    field_simp [hne] <;> ring
  have hZ:1≤|(z:ℝ)|:=by
    rcases lt_or_gt_of_ne hz with h|h
    · have h1:z≤-1:=by omega
      have hc:(z:ℝ)≤-1:=by exact_mod_cast h1
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h1:1≤z:=by omega
      have hc:(1:ℝ)≤(z:ℝ):=by exact_mod_cast h1
      have hz0:(0:ℝ)≤(z:ℝ):=zero_le_one.trans hc
      rw [abs_of_nonneg hz0]
      exact hc
  rw [he,abs_mul,abs_of_nonneg (by positivity:0≤Real.pi/(M:ℝ))]
  simpa using mul_le_mul_of_nonneg_right hZ (by positivity:0≤Real.pi/(M:ℝ))

/-- Bounded reciprocal cap, including exact phases of zero distance. -/
def distCap (δ d:ℝ):ℝ:=if d≤δ then 1 else δ/d

def phaseCap (N:ℕ)(x:ℝ):ℝ:=distCap (1/(N:ℝ)) (phaseDist x)

lemma distCap_nonneg {δ d:ℝ}(hδ:0≤δ)(hd:0≤d):0≤distCap δ d:=by
  unfold distCap
  split_ifs <;> positivity

lemma distCap_le_one {δ d:ℝ}(hδ:0≤δ)(hd:0≤d):distCap δ d≤1:=by
  unfold distCap
  split_ifs with h
  · rfl
  · exact (div_le_one (by linarith)).mpr (le_of_not_ge h)

lemma distCap_scale {δ d a:ℝ}(ha:0<a):
    distCap δ (a*d)=distCap (δ/a) d:=by
  unfold distCap
  have he:a*d≤δ↔d≤δ/a:=by rw [le_div_iff₀ ha,mul_comm]
  by_cases h:a*d≤δ
  · rw [if_pos h,if_pos (he.mp h)]
  · rw [if_neg h,if_neg (fun h' =>h (he.mpr h'))]
    simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

lemma phase_root_eq (A u:ℝ){b:ℤ}(hb:b≠0):
    phaseDist (A+(b:ℝ)*u)=
      |(b:ℝ)| * |u-(2*Real.pi*(wrapIndex (A+(b:ℝ)*u):ℝ)-A)/(b:ℝ)|:=by
  have hb':(b:ℝ)≠0:=by exact_mod_cast hb
  let m:=wrapIndex (A+(b:ℝ)*u)
  change |A+(b:ℝ)*u-2*Real.pi*(m:ℝ)|=
    |(b:ℝ)| * |u-(2*Real.pi*(m:ℝ)-A)/(b:ℝ)|
  rw [←abs_mul]
  congr 1
  field_simp [hb'] <;> ring

#print axioms wrapped_grid_separated
#print axioms circlePhase_chord
end Erdos1991Cesaro.Uniform
