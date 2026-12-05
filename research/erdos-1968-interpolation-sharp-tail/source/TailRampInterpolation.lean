module
public import TailRampScale
public import TailEnvelope

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open Set Filter Finset Polynomial MeasureTheory
open scoped Classical BigOperators Topology Polynomial

def tailClip (v:ℝ) : ℝ := min 1 (max (-1) v)

def tailRamp (η c y:ℝ) : ℝ := tailClip ((c-y)/(η/4))

def tailRampMix (η c d lam y:ℝ) : ℝ :=
  lam*tailRamp η c y+(1-lam)*tailRamp η d y

theorem tailClip_abs_le (v:ℝ) : |tailClip v|≤1 := by
  unfold tailClip
  exact abs_le.mpr ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

private theorem tailClip_of_abs_le {v:ℝ}(h:|v|≤1) : tailClip v=v := by
  unfold tailClip
  rw [max_eq_right (abs_le.mp h).1,min_eq_right (abs_le.mp h).2]

private theorem tailClip_mono : Monotone tailClip :=
  fun x y h=>min_le_min le_rfl (max_le_max le_rfl h)

private theorem tailClip_neg (v:ℝ) : tailClip (-v)= -tailClip v := by
  by_cases h:v≤-1
  · have hv : tailClip v = -1 := by
      unfold tailClip
      rw [max_eq_left h,min_eq_right (by norm_num : (-1:ℝ)≤1)]
    have hn : tailClip (-v)=1 := by
      unfold tailClip
      rw [max_eq_right (by linarith : -1≤ -v),min_eq_left (by linarith : 1≤ -v)]
    norm_num [hv,hn]
  · by_cases h':1≤v
    · have hv : tailClip v=1 := by
        unfold tailClip
        rw [max_eq_right (by linarith : -1≤v),min_eq_left h']
      have hn : tailClip (-v)= -1 := by
        unfold tailClip
        rw [max_eq_left (by linarith : -v≤ -1),min_eq_right (by norm_num : (-1:ℝ)≤1)]
      norm_num [hv,hn]
    · have hh : |v|≤1 := abs_le.mpr ⟨le_of_not_ge h,le_of_not_ge h'⟩
      rw [tailClip_of_abs_le (by simpa only [abs_neg] using hh),tailClip_of_abs_le hh]

private theorem ramp_mix_near {η c d lam x y:ℝ} (hη:0<η)
    (hc:|c-x|≤η/8)(hd:|d-x|≤η/8)
    (hcenter:lam*c+(1-lam)*d=x)(hy:|x-y|≤η/8) :
    tailRampMix η c d lam y=(x-y)/(η/4) := by
  have hη4 : 0<η/4 := by positivity
  have h₁ : |(c-y)/(η/4)|≤1 := by
    rw [abs_div,abs_of_pos hη4,div_le_one hη4]
    rcases abs_le.mp hc with ⟨hc1,hc2⟩
    rcases abs_le.mp hy with ⟨hy1,hy2⟩
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h₂ : |(d-y)/(η/4)|≤1 := by
    rw [abs_div,abs_of_pos hη4,div_le_one hη4]
    rcases abs_le.mp hd with ⟨hd1,hd2⟩
    rcases abs_le.mp hy with ⟨hy1,hy2⟩
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  unfold tailRampMix tailRamp
  rw [tailClip_of_abs_le h₁,tailClip_of_abs_le h₂]
  calc
    _ = (lam*c+(1-lam)*d-y)/(η/4) := by ring
    _ = _ := by rw [hcenter]

private theorem ramp_mix_anti_y {η c d lam:ℝ}(hη:0<η)
    (hlam0:0≤lam)(hlam1:lam≤1) : Antitone (tailRampMix η c d lam) := by
  intro y z hyz
  unfold tailRampMix tailRamp
  exact add_le_add (mul_le_mul_of_nonneg_left (tailClip_mono
    (div_le_div_of_nonneg_right (sub_le_sub_left hyz _) (by positivity))) hlam0)
    (mul_le_mul_of_nonneg_left (tailClip_mono
    (div_le_div_of_nonneg_right (sub_le_sub_left hyz _) (by positivity))) (sub_nonneg.mpr hlam1))

private theorem ramp_mix_lower {η c d lam x y:ℝ} (hη:0<η)
    (hc:|c-x|≤η/8)(hd:|d-x|≤η/8)
    (hlam0:0≤lam)(hlam1:lam≤1)(hcenter:lam*c+(1-lam)*d=x)(hy:y<x) :
    (x-y)/max η |x-y|≤tailRampMix η c d lam y := by
  have hxy : 0<x-y := sub_pos.mpr hy
  by_cases hnear:x-y≤η/8
  · rw [ramp_mix_near hη hc hd hcenter (by simpa only [abs_of_pos hxy] using hnear)]
    exact div_le_div_of_nonneg_left hxy.le (by positivity) (by
      have h:=le_max_left η |x-y|
      linarith)
  · by_cases hmid:x-y≤η/2
    · have hnear' : |x-(x-η/8)|≤η/8 := by
        rw [show x-(x-η/8)=η/8 by ring,abs_of_pos (by positivity)]
      have hhalf : tailRampMix η c d lam (x-η/8)=1/2 := by
        rw [ramp_mix_near hη hc hd hcenter hnear']
        field_simp <;> ring
      have hcmp := ramp_mix_anti_y (c:=c) (d:=d) hη hlam0 hlam1
        (show y≤x-η/8 by linarith [lt_of_not_ge hnear])
      rw [hhalf] at hcmp
      apply le_trans _ hcmp
      apply (div_le_iff₀ ((le_max_left _ _).trans_lt' hη)).2
      have hmax := le_max_left η |x-y|
      linarith
    · have hh₁ : 1≤(c-y)/(η/4) := by
        apply (le_div_iff₀ (by positivity)).2
        linarith [(abs_le.mp hc).1,lt_of_not_ge hmid]
      have hh₂ : 1≤(d-y)/(η/4) := by
        apply (le_div_iff₀ (by positivity)).2
        linarith [(abs_le.mp hd).1,lt_of_not_ge hmid]
      have h1 (v:ℝ)(hv:1≤v):tailClip v=1:=by
        unfold tailClip
        rw [max_eq_right (by linarith : -1≤v),min_eq_left hv]
      unfold tailRampMix tailRamp
      rw [h1 _ hh₁,h1 _ hh₂,mul_one,mul_one,show lam+(1-lam)=1 by ring]
      exact (div_le_one ((le_max_left _ _).trans_lt' hη)).2
        ((le_abs_self (x-y)).trans (le_max_right _ _))

/-- Convex interpolation of the two fixed adjacent ramp centers gives a
sharp reciprocal-distance lower bound in the original interpolation variable. -/
theorem tailRampMix_quotient {η c d lam x y:ℝ} (hη:0<η)
    (hc:|c-x|≤η/8)(hd:|d-x|≤η/8)
    (hlam0:0≤lam)(hlam1:lam≤1)(hcenter:lam*c+(1-lam)*d=x)(hxy:x≠y) :
    1/max η |x-y|≤tailRampMix η c d lam y/(x-y) := by
  have hmax : 0<max η |x-y|:=hη.trans_le (le_max_left _ _)
  by_cases hy:y<x
  · have h:=ramp_mix_lower hη hc hd hlam0 hlam1 hcenter hy
    exact (div_le_div_iff₀ hmax (sub_pos.mpr hy)).2
      (by simpa only [one_mul] using (div_le_iff₀ hmax).1 h)
  · have hy':x<y:=lt_of_le_of_ne (le_of_not_gt hy) hxy
    have hc' : |-c-(-x)|≤η/8 := by rw [show -c-(-x)=-(c-x) by ring,abs_neg]; exact hc
    have hd' : |-d-(-x)|≤η/8 := by rw [show -d-(-x)=-(d-x) by ring,abs_neg]; exact hd
    have hcenter' : lam*(-c)+(1-lam)*(-d)= -x := by nlinarith only [hcenter]
    have h:=ramp_mix_lower hη hc' hd' hlam0 hlam1 hcenter' (neg_lt_neg hy')
    have he : tailRampMix η (-c) (-d) lam (-y)= -tailRampMix η c d lam y := by
      unfold tailRampMix tailRamp
      simp only [show -c-(-y)=-(c-y) by ring,show -d-(-y)=-(d-y) by ring,
        neg_div,tailClip_neg]
      ring
    rw [he,show -x-(-y)=-(x-y) by ring,abs_neg] at h
    have hq : 1/max η |x-y| ≤ (-tailRampMix η c d lam y)/(-(x-y)) :=
      (div_le_div_iff₀ hmax (by linarith)).2
        (by simpa only [one_mul] using (div_le_iff₀ hmax).1 h)
    simpa only [neg_div_neg_eq] using hq

def tailRowSign {n:ℕ}(R:Row n)(i:Fin n):ℝ :=
  if 0≤rowSignedWeight R i then 1 else -1

private theorem tailRowSign_abs {n:ℕ}(R:Row n)(i:Fin n) :
    |tailRowSign R i|=1 := by unfold tailRowSign; split <;> norm_num

private theorem tailRowSign_mul {n:ℕ}(R:Row n)(i:Fin n) :
    rowSignedWeight R i*tailRowSign R i=rowWeight R i := by
  rw [←rowSignedWeight_abs]
  unfold tailRowSign
  split_ifs with h
  · rw [mul_one,abs_of_nonneg h]
  · rw [mul_neg_one,abs_of_neg (lt_of_not_ge h)]

def tailRampPoly {n:ℕ}(R:Row n)(η c:ℝ):ℝ[X] :=
  rowInterpolate R (fun i=>tailRowSign R i*tailRamp η c (node R i))

theorem tailRampPoly_admissible {n:ℕ}(R:Row n)(hn:0<n)(η c:ℝ) :
    admissibleTail R (tailRampPoly R η c) := by
  unfold tailRampPoly
  apply rowInterpolate_admissible R hn
  intro i
  rw [abs_mul,tailRowSign_abs,one_mul]
  exact tailClip_abs_le _

private theorem tailRampPoly_eval {n:ℕ}(R:Row n)(hn:0<n)(η c:ℝ)
    {x:ℝ}(hx:∀ i:Fin n,x≠node R i) :
    (tailRampPoly R η c).eval x =
      (∑ i,rowWeight R i*tailRamp η c (node R i)/(x-node R i))/rowGReal R x := by
  unfold tailRampPoly
  rw [rowInterpolate_eval_fraction R hn _ hx]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = (rowSignedWeight R i*tailRowSign R i)*tailRamp η c (node R i)/(x-node R i) := by ring
    _ = _ := by rw [tailRowSign_mul]

/-- On every short pair of grid-center brackets, one of the two FIXED
actual bounded-data polynomials witnesses the strict bad set. -/
theorem scaleBad_adjacent_ramp {n:ℕ}(R:Row n)(hn:0<n)
    {A Δ:ℝ}(hA:0<A)(hΔ:0<Δ)(j:ℕ){c d x:ℝ}
    (hc:c≤x)(hd:x≤d)(hcd:c<d)(hlen:d-c≤scaleEta Δ j/8)
    (hx:x∈scaleBad R (Real.pi*A/2) Δ j) :
    A < |(tailRampPoly R (scaleEta Δ j) c).eval x| ∨
    A < |(tailRampPoly R (scaleEta Δ j) d).eval x| := by
  let η:=scaleEta Δ j
  let lam:ℝ:=(d-x)/(d-c)
  have hη:0<η:=Real.exp_pos _
  have hlam0:0≤lam:=div_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hcd.le)
  have hlam1:lam≤1:=(div_le_one (sub_pos.mpr hcd)).2 (by linarith)
  have hcenter:lam*c+(1-lam)*d=x := by
    dsimp [lam]; field_simp [sub_ne_zero.mpr hcd.ne']; ring
  have hc' : |c-x|≤η/8 := by rw [abs_of_nonpos (sub_nonpos.mpr hc)]; linarith
  have hd' : |d-x|≤η/8 := by rw [abs_of_nonneg (sub_nonneg.mpr hd)]; linarith
  have hxne:∀ i:Fin n,x≠node R i:=hx.2.1
  let J:=∑ i:Fin n,rowWeight R i/max η |x-node R i|
  have hJ : A*|rowGReal R x|<J := by
    have h:=hx.2.2
    rw [rowG_real_eq,Complex.norm_real,Real.norm_eq_abs] at h
    have hu:=scaleJ_le_ramp_sum R hΔ j x
    change scaleJ R Δ j x≤(Real.pi/2)*J at hu
    have hh : Real.pi/2*(A*|rowGReal R x|)<Real.pi/2*J := by linarith only [h,hu]
    exact lt_of_mul_lt_mul_left hh (by positivity)
  let S:=∑ i:Fin n,rowWeight R i*tailRampMix η c d lam (node R i)/(x-node R i)
  have hJS : J≤S := by
    apply Finset.sum_le_sum
    intro i _
    have h := tailRampMix_quotient hη hc' hd' hlam0 hlam1 hcenter (hxne i)
    calc
      _ = rowWeight R i*(1/max η |x-node R i|) := by ring
      _ ≤ rowWeight R i*(tailRampMix η c d lam (node R i)/(x-node R i)) :=
        mul_le_mul_of_nonneg_left h (rowWeight_pos R i).le
      _ = _ := by ring
  have hmix : lam*(tailRampPoly R η c).eval x+(1-lam)*(tailRampPoly R η d).eval x=S/rowGReal R x := by
    rw [tailRampPoly_eval R hn _ _ hxne,tailRampPoly_eval R hn _ _ hxne]
    rw [←mul_div_assoc,←mul_div_assoc,←add_div]
    unfold S tailRampMix
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hgne:=rowG_real_ne_zero R hn hxne
  have hS : 0<S := (mul_pos hA (abs_pos.mpr hgne)).trans (hJ.trans_le hJS)
  have hstrict : A < |S/rowGReal R x| := by
    rw [abs_div,abs_of_pos hS,lt_div_iff₀ (abs_pos.mpr hgne)]
    exact hJ.trans_le hJS
  by_contra! hnone
  have hAbs := abs_add_le (lam*(tailRampPoly R η c).eval x) ((1-lam)*(tailRampPoly R η d).eval x)
  rw [abs_mul,abs_mul,abs_of_nonneg hlam0,abs_of_nonneg (sub_nonneg.mpr hlam1)] at hAbs
  rw [hmix] at hAbs
  have hu:=add_le_add (mul_le_mul_of_nonneg_left hnone.1 hlam0)
    (mul_le_mul_of_nonneg_left hnone.2 (sub_nonneg.mpr hlam1))
  linarith only [hAbs,hu,hstrict]

end Erdos1968Tail
