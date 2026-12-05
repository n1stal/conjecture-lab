module
public import KLRLeadingUnity
public import KLRLeadingHarmonic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section
noncomputable section

namespace KLR2025
open Polynomial Finset MeasureTheory Set Filter
open scoped BigOperators Classical ENNReal Topology

theorem leadingConstant_continuousAt {t:ℝ}(ht:0<t)(ht1:t<1):
    ContinuousAt leadingConstant t := by
  unfold leadingConstant
  have harg : 1-t^2 ≠ 0 := ne_of_gt (by nlinarith)
  have h1 : ContinuousAt (fun x:ℝ => 1-x^2) t := by fun_prop
  have h2 : ContinuousAt (fun x:ℝ => Real.log (1-x^2)) t :=
    ContinuousAt.log (f:=fun x:ℝ=>1-x^2) h1 harg
  exact continuousAt_const.mul h2

/-- Any threshold strictly below the claimed sharp constant is beaten by
a fixed pair of interior compact radius and level. -/
theorem leading_interior_approx {t A:ℝ}(ht:0<t)(ht1:t<1)
    (hA:A<leadingConstant t) :
    ∃ r s:ℝ,0<r ∧ r<1 ∧ 0<s ∧ s<t ∧ A<r^2*leadingConstant s := by
  let f : ℝ→ℝ := fun x => x^2*leadingConstant (x*t)
  have hf : ContinuousAt f 1 := by
    have h := leadingConstant_continuousAt ht ht1
    have h' : ContinuousAt (fun x:ℝ => leadingConstant (x*t)) 1 := by
      have hc : ContinuousAt (fun x:ℝ=>x*t) 1 := by fun_prop
      exact ContinuousAt.comp' (f:=fun x:ℝ=>x*t) (g:=leadingConstant)
        (show ContinuousAt leadingConstant ((1:ℝ)*t) by simpa using h) hc
    have hs : ContinuousAt (fun x:ℝ=>x^2) 1 := by fun_prop
    exact hs.mul h'
  have hlim : Tendsto f (𝓝[<] (1:ℝ)) (𝓝 (leadingConstant t)) := by
    have hh : Tendsto f (𝓝[<] (1:ℝ)) (𝓝 (f 1)) := hf.continuousWithinAt
    have he : f 1=leadingConstant t := by simp[f]
    rwa [he] at hh
  have hgood := (tendsto_order.mp hlim).1 A hA
  have hbetween : ∀ᶠ x:ℝ in 𝓝[<] (1:ℝ), x∈Set.Ioo (0:ℝ) 1 :=
    Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨r,hr,hG⟩ := (hbetween.and hgood).exists
  refine ⟨r,r*t,hr.1,hr.2,mul_pos hr.1 ht,?_,hG⟩
  simpa using mul_lt_mul_of_pos_right hr.2 ht

/-- A bounded scaled-area sequence satisfies the sharp asymptotic lower
threshold for every A below the limiting constant. -/
theorem leading_eventual_lower {t B A:ℝ}(ht:0<t)(ht1:t<1)
    (a:∀n:ℕ,Fin n→ℂ)(hunit:∀n i,‖a n i‖≤1)
    (hbounded:∀ᶠ n:ℕ in atTop,(n:ℝ)*evalLemArea (rootPolynomial (a n)) t≤B)
    (hA:A<leadingConstant t) :
    ∀ᶠ n:ℕ in atTop, A < (n:ℝ)*evalLemArea (rootPolynomial (a n)) t := by
  obtain ⟨r,s,hr,hr1,hs,hst,hM⟩ := leading_interior_approx ht ht1 hA
  have hexcl := leading_compact_exclusion ht ht1 a hunit hbounded hr hr1 hs hst
  filter_upwards [hexcl,eventually_ge_atTop (1:ℕ)] with n hfar hn
  exact hM.trans_le (leading_lower_from_exclusion (by omega) (hunit n)
    hs hst.le ht1 hr hfar)

/-- The same limiting constant is approached from above by actual unit
circle roots. -/
theorem leading_unity_eventual_strict {t A:ℝ}(ht:0<t)(ht1:t<1)
    (hA:leadingConstant t<A) :
    ∀ᶠ n:ℕ in atTop,(n:ℝ)*evalLemArea (rootPolynomial (unityRoots n)) t<A := by
  let f : ℝ→ℝ := fun x => x^2*leadingConstant t
  have hf : ContinuousAt f 1 := by
    unfold f
    fun_prop
  have hf' : Tendsto f (𝓝[>] (1:ℝ)) (𝓝 (leadingConstant t)) := by
    have hh : Tendsto f (𝓝[>] (1:ℝ)) (𝓝 (f 1)) := hf.continuousWithinAt
    have he : f 1=leadingConstant t := by simp[f]
    rwa [he] at hh
  have hgood := (tendsto_order.mp hf').2 A hA
  have hpos : ∀ᶠ u:ℝ in 𝓝[>] (1:ℝ), 1<u := self_mem_nhdsWithin
  obtain ⟨u,hu,hL⟩ := (hpos.and hgood).exists
  filter_upwards [leading_unity_eventual ht ht1 hu] with n hn
  exact hn.trans_lt hL

end KLR2025
