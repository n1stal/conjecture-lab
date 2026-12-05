module
public import RootSumTangentBounds

@[expose] public section
noncomputable section
namespace Erdos1976RootSum
open Real Set

theorem quad_slope_antitone {m T : ℝ} (hm : 0<m) (hmT : m≤T)
    (hTsq : T^2<1/8) :
    AntitoneOn (factorSlope m T adaptiveQuad adaptiveQuadSlope) (Ioc 0 (3/2:ℝ)) := by
  have hT := hm.trans_le hmT
  have hd : ∀ x>0, HasDerivAt (factorSlope m T adaptiveQuad adaptiveQuadSlope)
      (factorCurv m T adaptiveQuad adaptiveQuadSlope (fun _=>3) x) x :=
    fun x hx=>hasDerivAt_factorSlope hm hT hx (adaptiveQuad_pos hx)
      (hasDerivAt_adaptiveQuad x) (hasDerivAt_adaptiveQuadSlope x)
  apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
  · exact fun x hx => (hd x hx.1).continuousAt.continuousWithinAt
  · rw [interior_Ioc]
    exact fun x hx => (hd x hx.1).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(hd x hx.1).deriv]
    exact (quadCurv_negative hm hmT hTsq hx.1 hx.2.le).le

/-- Convenient mean-value slope bound on a positive interval. -/
private theorem interval_upper {f f' : ℝ→ℝ} {a b L : ℝ}
    (ha : 0<a) (hab : a≤b) (hd : ∀ x>0, HasDerivAt f (f' x) x)
    (hs : ∀ x ∈ Ioo a b, f' x≤L) :
    f b-f a≤L*(b-a) := by
  rcases hab.eq_or_lt with rfl|hlab
  · simp
  have hc : ContinuousOn f (Icc a b) :=
    fun x hx => (hd x (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f f' hlab hc
    (fun x hx=>(hd x (ha.trans hx.1)))
  have h := hs x hx
  rw [he] at h
  exact (div_le_iff₀ (sub_pos.mpr hlab)).mp h

private theorem interval_lower {f f' : ℝ→ℝ} {a b L : ℝ}
    (ha : 0<a) (hab : a≤b) (hd : ∀ x>0, HasDerivAt f (f' x) x)
    (hs : ∀ x ∈ Ioo a b, L≤f' x) :
    L*(b-a)≤f b-f a := by
  rcases hab.eq_or_lt with rfl|hlab
  · simp
  have hc : ContinuousOn f (Icc a b) :=
    fun x hx => (hd x (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f f' hlab hc
    (fun x hx=>(hd x (ha.trans hx.1)))
  have h := hs x hx
  rw [he] at h
  exact (le_div_iff₀ (sub_pos.mpr hlab)).mp h

/-- The actual adaptive logarithmic factor has a global supporting tangent
at the normalized mean x=1, throughout the parameter regime used in the
disk-root theorem. -/
theorem adaptive_tangent {m T x : ℝ} (hm : 0<m) (hmT : m≤T)
    (hTmax : T<7/20) (hTsq : T^2<1/8) (hx : 0<x) :
    factorLog m T adaptive x≤log (sinh T)+(T*cosh T/sinh T)*(x-1) := by
  have hT := hm.trans_le hmT
  let L := T*cosh T/sinh T
  have hL : 1<L := tangent_slope_gt_one hT
  have hone : factorLog m T adaptiveQuad 1=log (sinh T) := by
    rw [←factorLog_quad_eq (show (1:ℝ)≤breakpoint by linarith [breakpoint_bounds.1])]
    exact factorLog_one hm hT
  have hS1 : factorSlope m T adaptiveQuad adaptiveQuadSlope 1=L :=
    quadSlope_one hm hT
  have hd : ∀ y>0, HasDerivAt (factorLog m T adaptiveQuad)
      (factorSlope m T adaptiveQuad adaptiveQuadSlope y) y :=
    fun y hy => hasDerivAt_factorLog hm hT hy (adaptiveQuad_pos hy) (hasDerivAt_adaptiveQuad y)
  have hdl : ∀ y>0, HasDerivAt (factorLog m T (fun y=>2*y))
      (factorSlope m T (fun y=>2*y) (fun _=>2) y) y := by
    intro y hy
    apply hasDerivAt_factorLog hm hT hy (by positivity)
    simpa using (hasDerivAt_id y).const_mul (2:ℝ)
  have hmS := quad_slope_antitone hm hmT hTsq
  have hQ : ∀ y, 0<y → y≤3/2 →
      factorLog m T adaptiveQuad y≤log (sinh T)+L*(y-1) := by
    intro y hy hy'
    by_cases hyl : y≤1
    · have hh := interval_lower hy hyl hd (L:=L) (by
        intro z hz
        rw [←hS1]
        exact hmS (show z∈Ioc 0 (3/2:ℝ) from ⟨hy.trans hz.1,by linarith [hz.2]⟩)
          (by norm_num : (1:ℝ)∈Ioc 0 (3/2:ℝ)) hz.2.le)
      rw [hone] at hh
      linarith
    · have hh := interval_upper (a:=1) (b:=y) (by norm_num) (le_of_not_ge hyl) hd (L:=L)
        (by
          intro z hz
          rw [←hS1]
          exact hmS (by norm_num : (1:ℝ)∈Ioc 0 (3/2:ℝ))
            (show z∈Ioc 0 (3/2:ℝ) from ⟨by linarith [hz.1],hz.2.le.trans hy'⟩)
            hz.1.le)
      rw [hone] at hh
      linarith
  have hQ' : ∀ y, 3/2≤y → y≤breakpoint →
      factorLog m T adaptiveQuad y≤log (sinh T)+L*(y-1) := by
    intro y hy hy'
    have h0 := hQ (3/2) (by norm_num) le_rfl
    have hh := interval_upper (a:=3/2) (b:=y) (by norm_num) hy hd (L:=L)
      (by
        intro z hz
        exact (quadSlope_tail_lt_one hm hmT hTsq hz.1.le (hz.2.le.trans hy')).le.trans hL.le)
    linarith
  by_cases hsmall : x≤3/2
  · rw [factorLog_quad_eq (hsmall.trans (show 3/2≤breakpoint by linarith [breakpoint_bounds.1]))]
    exact hQ x hx hsmall
  · by_cases hmid : x≤breakpoint
    · rw [factorLog_quad_eq hmid]
      exact hQ' x (le_of_not_ge hsmall) hmid
    · have hb : 0<breakpoint := by linarith [breakpoint_bounds.1]
      have hbl : (3:ℝ)/2≤breakpoint := by linarith [breakpoint_bounds.1]
      have h0 := hQ' breakpoint hbl le_rfl
      rw [factorLog_seam] at h0
      have hh := interval_upper hb (le_of_not_ge hmid) hdl (L:=L) (by
        intro z hz
        exact (linearSlope_tail_lt_one hm hmT hTmax hz.1.le).le.trans hL.le)
      rw [factorLog_linear_eq (le_of_not_ge hmid)]
      linarith

#print axioms adaptive_tangent

end Erdos1976RootSum
