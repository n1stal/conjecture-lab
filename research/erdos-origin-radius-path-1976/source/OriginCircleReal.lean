module
public import OriginCircleBounds

@[expose] public section

noncomputable section

namespace Erdos1976Origin

private def rootEta : ℝ := 1/10^9
private def nearDelta : ℝ := 1/10^7

private theorem isolate_B_roots :
    ∃ a b c : ℝ, |a-circleC1|<rootEta ∧ |b-circleC2|<rootEta ∧
      3/5<c ∧ c<7/10 ∧ ∀w, B w=8*(w-a)*(w-b)*(w-c) := by
  have hcont : Continuous B := by unfold B; fun_prop
  obtain ⟨a,haL,haU,ha⟩ := root_between hcont
    (a:=circleC1-rootEta) (b:=circleC1+rootEta)
    (by norm_num [rootEta,circleC1]) (by norm_num [B,circleC1,rootEta])
    (by norm_num [B,circleC1,rootEta])
  obtain ⟨b,hbL,hbU,hb⟩ := root_between' hcont
    (a:=circleC2-rootEta) (b:=circleC2+rootEta)
    (by norm_num [rootEta,circleC2]) (by norm_num [B,circleC2,rootEta])
    (by norm_num [B,circleC2,rootEta])
  obtain ⟨c,hcL,hcU,hc⟩ := root_between hcont
    (a:=3/5) (b:=7/10) (by norm_num) (by norm_num [B]) (by norm_num [B])
  have hab : a < b := by norm_num [circleC1,circleC2,rootEta] at haU hbL; linarith
  have hbc : b < c := by norm_num [circleC2,rootEta] at hbU; linarith
  refine ⟨a,b,c,abs_lt.mpr ⟨by linarith,by linarith⟩,
    abs_lt.mpr ⟨by linarith,by linarith⟩,hcL,hcU,?_⟩
  intro w
  have ha' : a^3+(1/2:ℝ)*a^2-(1/2:ℝ)*a-1/8=0 := by unfold B at ha; linarith
  have hb' : b^3+(1/2:ℝ)*b^2-(1/2:ℝ)*b-1/8=0 := by unfold B at hb; linarith
  have hc' : c^3+(1/2:ℝ)*c^2-(1/2:ℝ)*c-1/8=0 := by unfold B at hc; linarith
  have hf := cubic_factor (1/2:ℝ) (-1/2) (-1/8) a b c
    (by linarith : a^3+(1/2:ℝ)*a^2+(-1/2:ℝ)*a+(-1/8:ℝ)=0)
    (by linarith : b^3+(1/2:ℝ)*b^2+(-1/2:ℝ)*b+(-1/8:ℝ)=0)
    (by linarith : c^3+(1/2:ℝ)*c^2+(-1/2:ℝ)*c+(-1/8:ℝ)=0)
    (ne_of_lt hab) (ne_of_lt (hab.trans hbc)) (ne_of_lt hbc) w
  unfold B
  nlinarith [hf]

private theorem near_G_positive (r w c : ℝ) (hr : 1<r) (hr7 : r^7=2)
    (hc : |c|≤1) (hT : ∀k≤7, |T k w|≤1)
    (hGc : 1<G r c) (hnear : |w-c|≤nearDelta) : 0<G r w := by
  have h := (abs_le.mp (circle_G_lip r w c hr hr7 hc hT)).1
  norm_num [nearDelta] at hnear
  linarith

private theorem far_gap {w c a : ℝ} (hnear : nearDelta < |w-c|)
    (ha : |a-c|<rootEta) : (1/10^8:ℝ)≤|w-a| := by
  have ht : |w-c|≤|w-a|+|a-c| := by
    rw [←show (w-a)+(a-c)=w-c by ring]
    exact abs_add_le _ _
  norm_num [nearDelta] at hnear
  norm_num [rootEta] at ha
  linarith

theorem circle_real_positive (r w : ℝ) (hr : 1<r) (hr7 : r^7=2)
    (hwlo : -1≤w) (hwhi : w≤cutX) (hT : ∀k≤7, |T k w|≤1) :
    0<4*(1-w)*B w^2+eps*G r w := by
  have hw : (1/2:ℝ)≤1-w := by norm_num [cutX] at hwhi; linarith
  have hbase : 0≤4*(1-w)*B w^2 := by
    exact mul_nonneg (by linarith) (sq_nonneg _)
  by_cases hn1 : |w-circleC1|≤nearDelta
  · have hG := near_G_positive r w circleC1 hr hr7
      (by norm_num [circleC1]) hT (circle_center1_positive r hr hr7) hn1
    exact add_pos_of_nonneg_of_pos hbase (mul_pos eps_pos hG)
  by_cases hn2 : |w-circleC2|≤nearDelta
  · have hG := near_G_positive r w circleC2 hr hr7
      (by norm_num [circleC2]) hT (circle_center2_positive r hr hr7) hn2
    exact add_pos_of_nonneg_of_pos hbase (mul_pos eps_pos hG)
  obtain ⟨a,b,c,ha,hb,hcL,hcU,hB⟩ := isolate_B_roots
  have ha' := far_gap (lt_of_not_ge hn1) ha
  have hb' := far_gap (lt_of_not_ge hn2) hb
  have hc' : (1/2:ℝ)≤|w-c| := by
    have h : w-c<0 := by norm_num [cutX] at hwhi; linarith
    rw [abs_of_neg h]
    norm_num [cutX] at hwhi
    linarith
  have hprod := mul_le_mul ha' hb' (by norm_num : (0:ℝ)≤1/10^8) (abs_nonneg _)
  have hprod' := mul_le_mul hprod hc' (by norm_num : (0:ℝ)≤1/2)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hBabs : (4/10^16:ℝ)≤|B w| := by
    rw [hB w,abs_mul,abs_mul,abs_mul]
    have h := mul_le_mul_of_nonneg_left hprod' (by norm_num : (0:ℝ)≤8)
    norm_num at h ⊢
    nlinarith
  have hsq : (4/10^16:ℝ)^2≤B w^2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4/10^16) hBabs 2
    simpa [sq_abs] using h
  have hbase' : (1/10^31:ℝ)<4*(1-w)*B w^2 := by
    have h := mul_le_mul hw hsq (sq_nonneg _) (by linarith : (0:ℝ)≤1-w)
    norm_num at h ⊢
    nlinarith
  have hG := (abs_le.mp (circle_G_abs r w hr hr7 hT)).1
  have hlow := mul_le_mul_of_nonneg_left hG eps_pos.le
  norm_num [eps] at hlow
  unfold eps
  nlinarith

end Erdos1976Origin
