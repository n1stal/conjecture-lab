module
public import TailRowWeight
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open Set Filter Finset Polynomial Complex
open scoped Classical BigOperators Topology Polynomial
open Erdos1991Cesaro

private theorem geometry_sum (s : ℝ) (m : ℕ) :
    (∑ k ∈ range m, s^k)*(1-s)=1-s^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,add_mul,ih,pow_succ]
    ring

private def resolventRatio (h x : ℝ) : ℂ[X] :=
  1-C ((1/(4+h^2):ℝ):ℂ)*((C (x:ℂ)-X)^2+C ((h^2:ℝ):ℂ))

private def resolventPoly (h x : ℝ) (m : ℕ) : ℂ[X] :=
  (C ((x:ℂ)-(h:ℂ)*I)-X)*C ((1/(4+h^2):ℝ):ℂ)*
    ∑ k ∈ range m,(resolventRatio h x)^k

private theorem resolventRatio_degree (h x : ℝ) :
    (resolventRatio h x).natDegree≤2 := by
  have hq : (C (x:ℂ)-X : ℂ[X]).natDegree≤1 := by
    exact (natDegree_sub_le _ _).trans (by simp)
  have hq2 : ((C (x:ℂ)-X : ℂ[X])^2).natDegree≤2 := by
    exact natDegree_pow_le.trans (by omega)
  have ha : (((C (x:ℂ)-X : ℂ[X])^2+C ((h^2:ℝ):ℂ))).natDegree≤2 := by
    exact (natDegree_add_le _ _).trans (by simpa using hq2)
  have hb : (C ((1/(4+h^2):ℝ):ℂ)*((C (x:ℂ)-X)^2+C ((h^2:ℝ):ℂ))).natDegree≤2 := by
    exact natDegree_mul_le.trans (by simpa using ha)
  unfold resolventRatio
  exact (natDegree_sub_le _ _).trans (by simpa using hb)

private theorem resolventPoly_degree (h x : ℝ) (m : ℕ) :
    (resolventPoly h x m).natDegree≤2*m+1 := by
  have h₁ : (C ((x:ℂ)-(h:ℂ)*I)-X : ℂ[X]).natDegree≤1 :=
    (natDegree_sub_le _ _).trans (by rw [natDegree_C,natDegree_X]; norm_num)
  have h₂ : ((C ((x:ℂ)-(h:ℂ)*I)-X)*C ((1/(4+h^2):ℝ):ℂ)).natDegree≤1 :=
    natDegree_mul_le.trans (by simpa using h₁)
  have h₃ : (∑ k ∈ range m,(resolventRatio h x)^k).natDegree≤2*m := by
    apply natDegree_sum_le_of_forall_le
    intro k hk
    have hr := resolventRatio_degree h x
    have hk' : k≤m := (mem_range.mp hk).le
    exact natDegree_pow_le.trans (by nlinarith only [Nat.mul_le_mul hk' hr])
  unfold resolventPoly
  exact natDegree_mul_le.trans (by omega)

private theorem resolvent_error {h x a : ℝ} (hh : 0<h)
    (hx : x∈Icc (-1:ℝ) 1) (ha : a∈Icc (-1:ℝ) 1) (m : ℕ) :
    ‖1/((x:ℂ)+(h:ℂ)*I-(a:ℂ))-(resolventPoly h x m).eval (a:ℂ)‖ ≤
      (1-h^2/(4+h^2))^m/h := by
  let D : ℝ := 4+h^2
  let d : ℝ := (x-a)^2+h^2
  let s : ℝ := 1-d/D
  let q : ℝ := 1-h^2/D
  let z : ℂ := (x:ℂ)+(h:ℂ)*I-(a:ℂ)
  let w : ℂ := (x:ℂ)-(h:ℂ)*I-(a:ℂ)
  have hD : 0<D := by dsimp [D]; positivity
  have hd : 0<d := by dsimp [d]; positivity
  have hdD : d≤D := by
    have hab : |x-a|≤2 := abs_le.mpr ⟨by linarith [hx.1,ha.2],by linarith [hx.2,ha.1]⟩
    have hp := pow_le_pow_left₀ (abs_nonneg _) hab 2
    rw [sq_abs] at hp
    dsimp [D,d]
    norm_num at hp
    linarith
  have hs0 : 0≤s := by dsimp [s]; exact sub_nonneg.mpr ((div_le_one hD).mpr hdD)
  have hsq : s≤q := by
    dsimp [s,q]
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_right (by dsimp [d]; linarith [sq_nonneg (x-a)]) hD.le
  have hz : h≤‖z‖ := by
    have hzIm : z.im=h := by simp [z,Complex.mul_im]
    simpa only [hzIm,abs_of_pos hh] using Complex.abs_im_le_norm z
  have hzne : z≠0 := norm_pos_iff.mp (hh.trans_le hz)
  have hzw : z*w=(d:ℂ) := by
    dsimp [z,w,d]
    push_cast
    linear_combination -((h:ℂ)^2)*Complex.I_sq
  have hratio : (resolventRatio h x).eval (a:ℂ)=(s:ℂ) := by
    unfold resolventRatio
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_sub,Polynomial.eval_X,
      Polynomial.eval_pow,Polynomial.eval_one,Polynomial.eval_add]
    dsimp [s,d,D]
    push_cast
    ring
  have hpoly : (resolventPoly h x m).eval (a:ℂ) =
      w*((1/D:ℝ):ℂ)*(∑ k ∈ range m,(s:ℂ)^k) := by
    unfold resolventPoly
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_sub,Polynomial.eval_X,
      Polynomial.eval_finsetSum,Polynomial.eval_pow,hratio,D,w]
  have hgeom : ((∑ k ∈ range m,(s:ℂ)^k)*(1-(s:ℂ)))=1-(s:ℂ)^m := by
    exact_mod_cast geometry_sum s m
  have hsd : (1-(s:ℂ))=((d/D:ℝ):ℂ) := by
    dsimp [s]
    push_cast
    ring
  have hiden : z*(resolventPoly h x m).eval (a:ℂ)=1-(s:ℂ)^m := by
    rw [hpoly]
    rw [show z*(w*((1/D:ℝ):ℂ)*(∑ k ∈ range m,(s:ℂ)^k)) =
      (z*w)*((1/D:ℝ):ℂ)*(∑ k ∈ range m,(s:ℂ)^k) by ring,hzw,←Complex.ofReal_mul]
    have he : d*(1/D)=d/D := by ring
    rw [he,←hsd,mul_comm (1-(s:ℂ)),hgeom]
  have he : 1/z-(resolventPoly h x m).eval (a:ℂ)=(s:ℂ)^m/z := by
    apply (eq_div_iff hzne).2
    rw [sub_mul,div_mul_cancel₀ _ hzne,mul_comm _ z,hiden]
    ring
  change ‖1/z-(resolventPoly h x m).eval (a:ℂ)‖≤q^m/h
  rw [he,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs0]
  exact (div_le_div_of_nonneg_left (pow_nonneg hs0 _) hh hz).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hs0 hsq m) hh.le)

/-- Fixed-height Cauchy difference vanishes uniformly over every true
row and all real anchors in [-1,1]. This follows from polynomial moment
cancellation, without assumptions on mesh or node spacing. -/
theorem rowG_small_uniform (h : ℝ) (hh : 0<h) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (R : Row n) (x : ℝ), x∈Icc (-1:ℝ) 1 →
      ‖rowG R ((x:ℂ)+(h:ℂ)*I)‖≤ε*rowGamma R h x := by
  let q : ℝ := 1-h^2/(4+h^2)
  have hq0 : 0≤q := by
    dsimp [q]
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have hq1 : q<1 := by
    dsimp [q]
    exact sub_lt_self _ (by positivity)
  have hc : 0<ε*(h/(4+h^2))*h := by positivity
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  obtain ⟨m,hm⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hc))
  have hsmall : q^m/h≤ε*(h/(4+h^2)) :=
    (div_le_iff₀ hh).mpr (hm m le_rfl).le
  filter_upwards [eventually_ge_atTop (2*m+3)] with n hn R x hx
  have hn0 : 0<n := by omega
  let p := resolventPoly h x m
  have hp : p.natDegree<n-1 := by
    have h := resolventPoly_degree h x m
    dsimp [p]
    omega
  have hmoment := rowComplexMoment_zero R hn0 p hp
  let z : ℂ := (x:ℂ)+(h:ℂ)*I
  have hG : rowG R z = ∑ i, (rowSignedWeight R i:ℂ)*
      (1/(z-(node R i:ℂ))-p.eval (node R i:ℂ)) := by
    simp only [mul_sub,Finset.sum_sub_distrib,hmoment,sub_zero,rowG,cauchyTransform]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change ‖rowG R z‖≤_
  rw [hG]
  calc
    _ ≤ ∑ i, ‖(rowSignedWeight R i:ℂ)*
        (1/(z-(node R i:ℂ))-p.eval (node R i:ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ i, rowWeight R i*(q^m/h) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,rowSignedWeight_abs]
      exact mul_le_mul_of_nonneg_left (resolvent_error hh hx (node_mem R i) m)
        (rowWeight_pos R i).le
    _ = q^m/h := by rw [←Finset.sum_mul,rowWeight_sum_one R hn0,one_mul]
    _ ≤ ε*(h/(4+h^2)) := hsmall
    _ ≤ ε*rowGamma R h x := mul_le_mul_of_nonneg_left (rowGamma_lower R hn0 hh hx) hε.le

end Erdos1968Tail
