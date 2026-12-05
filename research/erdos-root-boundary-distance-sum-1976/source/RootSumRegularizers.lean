module
public import RootSumAdaptive

@[expose] public section
noncomputable section
namespace Erdos1976RootSum
open Real

def radial (a : ℝ) := exp (2*a)
def distanceFactor (a : ℝ) := 2*exp a*sinh a
def regU (a b : ℝ) := 4*sinh ((a+b)/2)^2
def regV (a b c d : ℝ) :=
  4*radial a*radial b*sinh ((c+d)/2)^2-(radial a-radial b)^2

theorem radial_pos (a : ℝ) : 0<radial a := Real.exp_pos _
theorem distanceFactor_pos {a : ℝ} (ha : 0<a) : 0<distanceFactor a := by
  unfold distanceFactor
  exact mul_pos (mul_pos (by norm_num) (exp_pos a)) (sinh_pos_iff.mpr ha)

theorem distanceFactor_eq_radial (a : ℝ) : distanceFactor a=radial a-1 := by
  unfold distanceFactor radial
  rw [Real.sinh_eq,show exp (2*a)=exp a*exp a by rw [←exp_add]; congr 1 <;> ring]
  have h : exp a*exp (-a)=1 := by rw [←exp_add,add_neg_cancel,exp_zero]
  nlinarith

theorem radial_variance (a b : ℝ) :
    (radial a-radial b)^2=4*radial a*radial b*sinh (a-b)^2 := by
  have h : radial a-radial b=2*exp (a+b)*sinh (a-b) := by
    unfold radial
    rw [sinh_eq]
    have h1 : exp (a+b)*exp (a-b)=exp (2*a) := by
      rw [←exp_add]; congr 1 <;> ring
    have h2 : exp (a+b)*exp (-(a-b))=exp (2*b) := by
      rw [←exp_add]; congr 1 <;> ring
    nlinarith
  rw [h]
  have he : exp (a+b)^2=radial a*radial b := by
    unfold radial
    rw [pow_two,←exp_add,←exp_add]; congr 1 <;> ring
  calc
    _ = 4*exp (a+b)^2*sinh (a-b)^2 := by ring
    _ = _ := by rw [he]; ring

theorem adaptive_scaled_pair {m a b : ℝ} (hm : 0<m) (ha : 0<a) (hb : 0<b) :
    √(a^2+b^2-a*b) ≤ (m*adaptive (a/m)+m*adaptive (b/m))/2 := by
  have h := adaptive_pair (div_pos ha hm) (div_pos hb hm)
  have hrad : 0≤a^2+b^2-a*b := by nlinarith [sq_nonneg (a-b),sq_nonneg a,sq_nonneg b]
  have hrad' : 0≤(a/m)^2+(b/m)^2-(a/m)*(b/m) :=
    by nlinarith [sq_nonneg (a/m-b/m),sq_nonneg (a/m),sq_nonneg (b/m)]
  have hsc : m*√((a/m)^2+(b/m)^2-(a/m)*(b/m))=√(a^2+b^2-a*b) := by
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt hrad',Real.sq_sqrt hrad]
    field_simp [hm.ne'] <;> ring
  have hmul := mul_le_mul_of_nonneg_left h hm.le
  have hmul' : m*(2*√((a/m)^2+(b/m)^2-(a/m)*(b/m))) =
      2*√(a^2+b^2-a*b) := by rw [←hsc]; ring
  rw [hmul'] at hmul
  nlinarith

theorem regU_lower (a b : ℝ) : 4*sinh a*sinh b≤regU a b := by
  unfold regU
  linarith [sinh_mean_ge_mul a b]

theorem regV_lower {m a b : ℝ} (hm : 0<m) (ha : 0<a) (hb : 0<b) :
    4*radial a*radial b*sinh a*sinh b ≤
      regV a b (m*adaptive (a/m)) (m*adaptive (b/m)) := by
  have h1 := adaptive_scaled_pair hm ha hb
  have h2 := sinh_variance_compare ha.le hb.le
  have hs : 0≤sinh (√(a^2+b^2-a*b)) :=
    (Real.sinh_nonneg_iff.mpr (Real.sqrt_nonneg _))
  have h3 := pow_le_pow_left₀ hs (Real.sinh_le_sinh.mpr h1) 2
  have h4 : sinh (a-b)^2+sinh a*sinh b ≤
      sinh ((m*adaptive (a/m)+m*adaptive (b/m))/2)^2 := h2.trans h3
  have hh := mul_le_mul_of_nonneg_left h4 (show 0≤4*radial a*radial b by
    have ha := radial_pos a
    have hb := radial_pos b
    positivity)
  unfold regV
  rw [radial_variance]
  nlinarith

theorem regU_pos {a b : ℝ} (ha : 0<a) (hb : 0<b) : 0<regU a b := by
  apply lt_of_lt_of_le ?_ (regU_lower a b)
  exact mul_pos (mul_pos (by norm_num) (sinh_pos_iff.mpr ha)) (sinh_pos_iff.mpr hb)

theorem regV_pos {m a b : ℝ} (hm : 0<m) (ha : 0<a) (hb : 0<b) :
    0<regV a b (m*adaptive (a/m)) (m*adaptive (b/m)) := by
  apply lt_of_lt_of_le ?_ (regV_lower hm ha hb)
  have ha' := radial_pos a
  have hb' := radial_pos b
  have hs := sinh_pos_iff.mpr ha
  have ht := sinh_pos_iff.mpr hb
  positivity

theorem regularizers_product {m a b : ℝ} (hm : 0<m) (ha : 0<a) (hb : 0<b) :
    (distanceFactor a*distanceFactor b)^2 ≤
      regU a b*regV a b (m*adaptive (a/m)) (m*adaptive (b/m)) := by
  have hU := regU_lower a b
  have hV := regV_lower hm ha hb
  have h0 : 0≤4*sinh a*sinh b := by
    have h1 := sinh_pos_iff.mpr ha
    have h2 := sinh_pos_iff.mpr hb
    positivity
  have h := mul_le_mul hU hV (by
    have h1 := sinh_pos_iff.mpr ha
    have h2 := sinh_pos_iff.mpr hb
    have h3 := radial_pos a
    have h4 := radial_pos b
    positivity) (regU_pos ha hb).le
  have he : (distanceFactor a*distanceFactor b)^2 =
      (4*sinh a*sinh b)*(4*radial a*radial b*sinh a*sinh b) := by
    unfold distanceFactor radial
    rw [show exp (2*a)=exp a*exp a by rw [←exp_add]; congr 1 <;> ring,
      show exp (2*b)=exp b*exp b by rw [←exp_add]; congr 1 <;> ring]
    ring
  rwa [←he] at h

end Erdos1976RootSum
