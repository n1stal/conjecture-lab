module
public import OriginBase

@[expose] public section

noncomputable section

namespace Erdos1976Origin

/-- The real Chebyshev recurrence used in the actual complex circle estimate. -/
def T : ℕ → ℝ → ℝ
  | 0,w => 1
  | 1,w => w
  | n+2,w => 2*w*T (n+1) w - T n w

def B (w : ℝ) : ℝ := 8*w^3+4*w^2-4*w-1

def pair (r w : ℝ) (j : ℕ) : ℝ :=
  (r^j+2*r^(7-j))*T j w-(r^(7-j)+2*r^j)*T (7-j) w

def G (r w : ℝ) : ℝ := 2*pair r w 1+24*pair r w 2+128*pair r w 3

def circleC1 : ℝ := -900968868 / 10^9
def circleC2 : ℝ := -222520934 / 10^9
def circleLo : ℝ := 11040895136 / 10^10
def circleHi : ℝ := 11040895137 / 10^10

private theorem radius_bounds (r : ℝ) (hr : 1<r) (hr7 : r^7=2) :
    circleLo ≤ r ∧ r ≤ circleHi := by
  constructor
  · by_contra! h
    have hh := pow_le_pow_left₀ (show 0≤r by linarith) h.le 7
    rw [hr7] at hh
    norm_num [circleLo] at hh
  · by_contra! h
    have hh := pow_le_pow_left₀ (show 0≤circleHi by norm_num [circleHi]) h.le 7
    rw [hr7] at hh
    norm_num [circleHi] at hh

/-- Rational interval arithmetic: choose the lower (upper) power for a
nonnegative (negative) coefficient. -/
private def lowerTerm (a : ℝ) (j : ℕ) : ℝ :=
  if 0≤a then a*circleLo^j else a*circleHi^j

private theorem lowerTerm_le {r : ℝ} (hlo : circleLo≤r) (hhi : r≤circleHi)
    (a : ℝ) (j : ℕ) : lowerTerm a j ≤ a*r^j := by
  have hl : circleLo^j ≤ r^j := pow_le_pow_left₀ (by norm_num [circleLo]) hlo j
  have hr : r^j ≤ circleHi^j := pow_le_pow_left₀ (by
    exact (show 0≤circleLo by norm_num [circleLo]).trans hlo) hhi j
  unfold lowerTerm
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left hl h
  · exact mul_le_mul_of_nonpos_left hr (le_of_lt (lt_of_not_ge h))

private def coefU (w : ℝ) (j : ℕ) (b : ℝ) : ℝ :=
  2*b*(T j w-2*T (7-j) w)
private def coefV (w : ℝ) (j : ℕ) (b : ℝ) : ℝ :=
  2*b*(2*T j w-T (7-j) w)

private def centerBound (w : ℝ) : ℝ :=
  lowerTerm (coefU w 1 1) 1 + lowerTerm (coefV w 1 1) 6 +
  lowerTerm (coefU w 2 12) 2 + lowerTerm (coefV w 2 12) 5 +
  lowerTerm (coefU w 3 64) 3 + lowerTerm (coefV w 3 64) 4

private lemma centerBound_le_G (r w : ℝ) (hr : 1<r) (hr7 : r^7=2) :
    centerBound w ≤ G r w := by
  obtain ⟨hl,hu⟩ := radius_bounds r hr hr7
  have he : G r w =
    coefU w 1 1*r + coefV w 1 1*r^6 +
    coefU w 2 12*r^2 + coefV w 2 12*r^5 +
    coefU w 3 64*r^3 + coefV w 3 64*r^4 := by
    unfold G pair coefU coefV
    norm_num <;> ring
  rw [he]
  unfold centerBound
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (by simpa using lowerTerm_le hl hu (coefU w 1 1) 1)
    (lowerTerm_le hl hu (coefV w 1 1) 6))
    (lowerTerm_le hl hu (coefU w 2 12) 2))
    (lowerTerm_le hl hu (coefV w 2 12) 5))
    (lowerTerm_le hl hu (coefU w 3 64) 3))
    (lowerTerm_le hl hu (coefV w 3 64) 4)

theorem circle_center1_positive (r : ℝ) (hr : 1<r) (hr7 : r^7=2) :
    1<G r circleC1 := by
  apply lt_of_lt_of_le _ (centerBound_le_G r circleC1 hr hr7)
  norm_num [centerBound,lowerTerm,coefU,coefV,circleC1,circleLo,circleHi,T]

theorem circle_center2_positive (r : ℝ) (hr : 1<r) (hr7 : r^7=2) :
    1<G r circleC2 := by
  apply lt_of_lt_of_le _ (centerBound_le_G r circleC2 hr hr7)
  norm_num [centerBound,lowerTerm,coefU,coefV,circleC2,circleLo,circleHi,T]

private lemma abs_diff_tri (a b : ℝ) : |a-b|≤|a|+|b| := by
  simpa [sub_eq_add_neg] using (abs_add_le a (-b))

private lemma coeff_bound (r : ℝ) (hr : 1<r) (hr7 : r^7=2)
    {a b : ℕ} (ha : a≤7) (hb : b≤7) : |r^a+2*r^b|≤6 := by
  have hr0 : 0<r := by linarith
  have hp (j : ℕ) (hj : j≤7) : r^j≤2 := by
    calc
      r^j ≤ r^7 := pow_le_pow_right₀ hr.le hj
      _ = 2 := hr7
  rw [abs_of_nonneg (by positivity)]
  linarith [hp a ha, hp b hb]

private lemma weighted_abs (a b c M : ℝ)
    (ha : |a|≤M) (hb : |b|≤M) (hc : |c|≤M) :
    |2*a+24*b+128*c|≤154*M := by
  have h1 := abs_add_le (2*a) (24*b)
  have h2 := abs_add_le (2*a+24*b) (128*c)
  rw [abs_mul,abs_mul] at h1
  rw [abs_mul] at h2
  norm_num at h1 h2
  linarith

private lemma pair_abs (r w : ℝ) (hr : 1<r) (hr7 : r^7=2)
    (hT : ∀k≤7, |T k w|≤1) {j : ℕ} (hj : j≤7) :
    |pair r w j|≤12 := by
  have hk : 7-j≤7 := by omega
  have ha := coeff_bound r hr hr7 hj hk
  have hb := coeff_bound r hr hr7 hk hj
  have h1 := mul_le_mul ha (hT j hj) (abs_nonneg _) (show (0:ℝ)≤6 by norm_num)
  have h2 := mul_le_mul hb (hT (7-j) hk) (abs_nonneg _) (show (0:ℝ)≤6 by norm_num)
  unfold pair
  have ht := abs_diff_tri ((r^j+2*r^(7-j))*T j w)
     ((r^(7-j)+2*r^j)*T (7-j) w)
  rw [abs_mul,abs_mul] at ht
  linarith

theorem circle_G_abs (r w : ℝ) (hr : 1<r) (hr7 : r^7=2)
    (hT : ∀k≤7, |T k w|≤1) : |G r w|≤1848 := by
  unfold G
  have h := weighted_abs _ _ _ 12
    (pair_abs r w hr hr7 hT (j:=1) (by decide))
    (pair_abs r w hr hr7 hT (j:=2) (by decide))
    (pair_abs r w hr hr7 hT (j:=3) (by decide))
  linarith

/-- Finite recurrence estimate; avoids any numerical or analytic derivative
assumptions on Chebyshev polynomials. -/
private lemma T_lip_step (w c : ℝ) (n : ℕ) (hc : |c|≤1)
    (hT : |T (n+1) w|≤1) (L0 L1 : ℝ)
    (h0 : |T n w-T n c|≤L0*|w-c|)
    (h1 : |T (n+1) w-T (n+1) c|≤L1*|w-c|) :
    |T (n+2) w-T (n+2) c|≤(2+2*L1+L0)*|w-c| := by
  have he : T (n+2) w-T (n+2) c =
      2*(w-c)*T (n+1) w + 2*c*(T (n+1) w-T (n+1) c) -
      (T n w-T n c) := by
    rw [T,T]
    ring
  rw [he]
  have ha := mul_le_mul_of_nonneg_left hT (abs_nonneg (2*(w-c)))
  have hb := mul_le_mul hc h1 (abs_nonneg _) (show (0:ℝ)≤1 by norm_num)
  have hc1 : |2*(w-c)*T (n+1) w|≤2*|w-c| := by
    rw [abs_mul,abs_mul]
    rw [abs_mul] at ha
    norm_num at ha ⊢
    linarith
  have hc2 : |2*c*(T (n+1) w-T (n+1) c)|≤2*L1*|w-c| := by
    rw [abs_mul,abs_mul]
    norm_num
    have h2 := mul_le_mul_of_nonneg_left hb (show (0:ℝ)≤2 by norm_num)
    nlinarith
  have hsum := abs_add_le (2*(w-c)*T (n+1) w)
    (2*c*(T (n+1) w-T (n+1) c))
  have hdiff := abs_diff_tri (2*(w-c)*T (n+1) w +
    2*c*(T (n+1) w-T (n+1) c)) (T n w-T n c)
  nlinarith

private lemma T_lip_6 (w c : ℝ) (hc : |c|≤1)
    (hT : ∀k≤7, |T k w|≤1) : ∀j≤6, |T j w-T j c|≤420*|w-c| := by
  have h0 : |T 0 w-T 0 c|≤0*|w-c| := by simp [T]
  have h1 : |T 1 w-T 1 c|≤1*|w-c| := by simp [T]
  have h2 : |T 2 w-T 2 c|≤4*|w-c| := by
    have h := T_lip_step w c 0 hc (hT 1 (by decide)) 0 1 h0 h1
    norm_num at h
    exact h
  have h3 : |T 3 w-T 3 c|≤11*|w-c| := by
    have h := T_lip_step w c 1 hc (hT 2 (by decide)) 1 4 h1 h2
    norm_num at h
    exact h
  have h4 : |T 4 w-T 4 c|≤28*|w-c| := by
    have h := T_lip_step w c 2 hc (hT 3 (by decide)) 4 11 h2 h3
    norm_num at h
    exact h
  have h5 : |T 5 w-T 5 c|≤69*|w-c| := by
    have h := T_lip_step w c 3 hc (hT 4 (by decide)) 11 28 h3 h4
    norm_num at h
    exact h
  have h6 : |T 6 w-T 6 c|≤168*|w-c| := by
    have h := T_lip_step w c 4 hc (hT 5 (by decide)) 28 69 h4 h5
    norm_num at h
    exact h
  intro j hj
  have hjs : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
  have hn := abs_nonneg (w-c)
  rcases hjs with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> linarith

private lemma pair_lip (r w c : ℝ) (hr : 1<r) (hr7 : r^7=2)
    (hc : |c|≤1) (hT : ∀k≤7, |T k w|≤1)
    {j : ℕ} (hj : 1≤j) (hj' : j≤6) :
    |pair r w j-pair r c j|≤5040*|w-c| := by
  have hk : 7-j≤6 := by omega
  have ha := coeff_bound r hr hr7 (hj'.trans (by decide)) (hk.trans (by decide))
  have hb := coeff_bound r hr hr7 (hk.trans (by decide)) (hj'.trans (by decide))
  have hL := T_lip_6 w c hc hT
  have h1 := mul_le_mul ha (hL j hj') (abs_nonneg _) (show (0:ℝ)≤6 by norm_num)
  have h2 := mul_le_mul hb (hL (7-j) hk) (abs_nonneg _) (show (0:ℝ)≤6 by norm_num)
  have he : pair r w j-pair r c j =
    (r^j+2*r^(7-j))*(T j w-T j c) -
    (r^(7-j)+2*r^j)*(T (7-j) w-T (7-j) c) := by unfold pair; ring
  rw [he]
  have ht := abs_diff_tri ((r^j+2*r^(7-j))*(T j w-T j c))
    ((r^(7-j)+2*r^j)*(T (7-j) w-T (7-j) c))
  rw [abs_mul,abs_mul] at ht
  nlinarith

theorem circle_G_lip (r w c : ℝ) (hr : 1<r) (hr7 : r^7=2)
    (hc : |c|≤1) (hT : ∀k≤7, |T k w|≤1) :
    |G r w-G r c|≤776160*|w-c| := by
  have he : G r w-G r c =
    2*(pair r w 1-pair r c 1)+24*(pair r w 2-pair r c 2)+
    128*(pair r w 3-pair r c 3) := by unfold G; ring
  rw [he]
  have h := weighted_abs _ _ _ (5040*|w-c|)
    (pair_lip r w c hr hr7 hc hT (j:=1) (by decide) (by decide))
    (pair_lip r w c hr hr7 hc hT (j:=2) (by decide) (by decide))
    (pair_lip r w c hr hr7 hc hT (j:=3) (by decide) (by decide))
  nlinarith

end Erdos1976Origin
