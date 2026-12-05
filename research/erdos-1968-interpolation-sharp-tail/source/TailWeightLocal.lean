module
public import TailPoissonKernel
public import TailRowWeight
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open Set Filter MeasureTheory Finset
open scoped BigOperators Classical ENNReal Topology

theorem scaleEta_pos (Δ:ℝ) (j:ℕ) : 0<scaleEta Δ j :=
  Real.exp_pos _

theorem scaleEta_le_one {Δ:ℝ} (hΔ:0≤Δ) (j:ℕ) : scaleEta Δ j≤1 := by
  unfold scaleEta scaleL
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) hΔ))

theorem scaleEta_antitone {Δ:ℝ} (hΔ:0≤Δ) : Antitone (scaleEta Δ) := by
  intro i j hij
  unfold scaleEta scaleL
  apply Real.exp_le_exp.mpr
  exact neg_le_neg (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hΔ)

theorem scaleL_pos {Δ:ℝ} (hΔ:0<Δ) {j:ℕ}(hj:0<j) : 0<scaleL Δ j :=
  mul_pos (by exact_mod_cast hj) hΔ

theorem scaleJ_pos {n:ℕ} (R:Row n) (hn:0<n) {Δ:ℝ}(hΔ:0<Δ){j:ℕ}(hj:0<j)(x:ℝ) :
    0<scaleJ R Δ j x := by
  unfold scaleJ
  apply mul_pos (div_pos hΔ (Real.exp_pos _))
  exact Finset.sum_pos (fun k _=>rowGamma_pos R hn (scaleEta_pos _ _) _) ⟨0,mem_range.mpr hj⟩

theorem continuous_rowGamma {n:ℕ}(R:Row n){h:ℝ}(hh:0<h) :
    Continuous (rowGamma R h) := by
  unfold rowGamma
  apply continuous_finsetSum
  intro i _
  exact continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
    (fun x=>ne_of_gt (by positivity))

theorem continuous_scaleJ {n:ℕ}(R:Row n){Δ:ℝ}(hΔ:0<Δ)(j:ℕ) :
    Continuous (scaleJ R Δ j) := by
  unfold scaleJ
  exact continuous_const.mul (continuous_finsetSum _ fun k _=>continuous_rowGamma R (scaleEta_pos _ _))

theorem continuous_scaleWeight {n:ℕ}(R:Row n)(hn:0<n){Δ:ℝ}(hΔ:0<Δ){j:ℕ}(hj:0<j) :
    Continuous (scaleWeight R Δ j) :=
  (continuous_rowGamma R (scaleEta_pos _ _)).div (continuous_scaleJ R hΔ j)
    (fun x=>(scaleJ_pos R hn hΔ hj x).ne')

private theorem denom_comparison {h η:ℝ} (hη:0<η)(hηh:η≤h)(x y a:ℝ) :
    h^2+(y-a)^2 ≤ (1+|x-y|/η)^2*(h^2+(x-a)^2) := by
  have hh:0<h:=hη.trans_le hηh
  let s:=Real.sqrt (h^2+(x-a)^2)
  let d:=|x-y|
  have hs:0<s:=Real.sqrt_pos.2 (by positivity)
  have hs2:s^2=h^2+(x-a)^2:=Real.sq_sqrt (by positivity)
  have hhs:h≤s:=by
    nlinarith [sq_nonneg (x-a)]
  have hxs:|x-a|≤s:=by
    have hx2 : |x-a|^2=(x-a)^2:=sq_abs _
    nlinarith [abs_nonneg (x-a), sq_nonneg h]
  have hds:0≤d:=abs_nonneg _
  have htri:|y-a|≤|x-a|+d:=by
    have h:=abs_add_le (x-a) (y-x)
    rw [show x-a+(y-x)=y-a by ring,abs_sub_comm y x] at h
    exact h
  have hsq: (y-a)^2≤(|x-a|+d)^2:=by
    rw [←sq_abs (y-a)]
    exact pow_le_pow_left₀ (abs_nonneg _) htri 2
  have hfirst:h^2+(y-a)^2≤(s+d)^2:=by
    have h:=mul_le_mul_of_nonneg_right hxs hds
    nlinarith [sq_abs (x-a)]
  have hmul:d≤d/η*s:=by
    have hηs:=hηh.trans hhs
    calc
      d = (d/η)*η := by field_simp [hη.ne']
      _ ≤ (d/η)*s := mul_le_mul_of_nonneg_left hηs (div_nonneg hds hη.le)
  have hsecond:s+d≤(1+d/η)*s:=by linarith
  have hthird:=pow_le_pow_left₀ (add_nonneg hs.le hds) hsecond 2
  rw [mul_pow,hs2] at hthird
  exact hfirst.trans hthird

theorem rowGamma_near_le {n:ℕ}(R:Row n){h η:ℝ}(hη:0<η)(hηh:η≤h)(x y:ℝ) :
    rowGamma R h x ≤ (1+|x-y|/η)^2*rowGamma R h y := by
  have hh:=hη.trans_le hηh
  unfold rowGamma
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hw:0≤rowWeight R i*h:=mul_nonneg (rowWeight_pos R i).le hh.le
  have hc:=denom_comparison hη hηh x y (node R i)
  have hd:=mul_le_mul_of_nonneg_left hc hw
  rw [←mul_div_assoc] 
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [hd]

theorem scaleJ_near_le {n:ℕ}(R:Row n)(hn:0<n){Δ:ℝ}(hΔ:0<Δ){j:ℕ}(hj:0<j)(x y:ℝ) :
    scaleJ R Δ j x ≤ (1+|x-y|/scaleEta Δ j)^2*scaleJ R Δ j y := by
  unfold scaleJ
  calc
    _ ≤ (Δ/scaleR Δ)*∑ k∈range j,(1+|x-y|/scaleEta Δ j)^2*rowGamma R (scaleEta Δ (k+1)) y := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hΔ.le (Real.exp_pos _).le)
      apply Finset.sum_le_sum
      intro k hk
      exact rowGamma_near_le R (scaleEta_pos _ _) (scaleEta_antitone hΔ.le (Nat.succ_le_of_lt (mem_range.mp hk))) x y
    _ = _ := by rw [←Finset.mul_sum]; ring


theorem scaleWeight_near_le {n:ℕ}(R:Row n)(hn:0<n){Δ:ℝ}(hΔ:0<Δ){j:ℕ}(hj:0<j)
    {x y:ℝ}(hxy:|x-y|≤scaleEta Δ j) :
    scaleWeight R Δ j x ≤16*scaleWeight R Δ j y := by
  have hη:=scaleEta_pos Δ j
  have hcoef : (1+|x-y|/scaleEta Δ j)^2≤4:=by
    have hd : |x-y|/scaleEta Δ j≤1:=(div_le_iff₀ hη).2 (by simpa using hxy)
    have hd0:=div_nonneg (abs_nonneg (x-y)) hη.le
    nlinarith
  have hg:=rowGamma_near_le R hη le_rfl x y
  have hg4:=hg.trans (mul_le_mul_of_nonneg_right hcoef (rowGamma_pos R hn hη y).le)
  have hJ:=scaleJ_near_le R hn hΔ hj y x
  rw [abs_sub_comm y x] at hJ
  have hJ4:=hJ.trans (mul_le_mul_of_nonneg_right hcoef (scaleJ_pos R hn hΔ hj x).le)
  unfold scaleWeight
  rw [←mul_div_assoc]
  apply (div_le_div_iff₀ (scaleJ_pos R hn hΔ hj x) (scaleJ_pos R hn hΔ hj y)).2
  calc
    _ ≤ (4*rowGamma R (scaleEta Δ j) y)*(4*scaleJ R Δ j x) :=
      mul_le_mul hg4 hJ4 (scaleJ_pos R hn hΔ hj y).le
        (mul_nonneg (by norm_num) (rowGamma_pos R hn hη y).le)
    _ = _ := by ring

end Erdos1968Tail
