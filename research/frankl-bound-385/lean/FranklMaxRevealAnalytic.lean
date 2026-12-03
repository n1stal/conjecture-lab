import FranklMaxHighTangent
import FranklMaxScalarReflect
import Mathlib.Analysis.Convex.Deriv
namespace FranklMaxCert.Reveal
open FranklEntropy
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

noncomputable def slp (x:ℝ):ℝ:=Real.log (1-x)-Real.log x
noncomputable def lam (q:ℝ):ℝ:=Real.binEntropy (q^2)/(2*Real.binEntropy q)
noncomputable def AA (q:ℝ):ℝ:=(q*slp (q^2)-lam q*slp q)/Real.binEntropy q
noncomputable def BB (q:ℝ):ℝ:=lam q-AA q*q
noncomputable def R (a b x:ℝ):ℝ:=Real.binEntropy (x^2)/2-(a*x+b)*Real.binEntropy x
noncomputable def Rp (a b x:ℝ):ℝ:=x*slp (x^2)-a*Real.binEntropy x-(a*x+b)*slp x
noncomputable def Rpp (a b x:ℝ):ℝ:=slp (x^2)-2/(1-x^2)-2*a*slp x+(a*x+b)/(x*(1-x))

theorem hder {x:ℝ} (hx:0<x) (ht:x<1):HasDerivAt Real.binEntropy (slp x) x:=
 Real.hasDerivAt_binEntropy hx.ne' ht.ne
theorem sqDer (x:ℝ):HasDerivAt (fun t:ℝ=>t^2) (2*x) x:=by
 convert (hasDerivAt_id x).pow 2 using 1 <;> first | rfl | norm_num

theorem slp_deriv {x:ℝ} (hx:0<x)(ht:x<1):HasDerivAt slp (-(1/(x*(1-x)))) x:=by
 have hm:1-x≠0:=ne_of_gt (sub_pos.mpr ht)
 have h1:HasDerivAt (fun t:ℝ=>1-t) (-1) x:=by convert (hasDerivAt_id x).const_sub 1 using 1 <;> simp
 have hl:=h1.log hm
 have hl2:=Real.hasDerivAt_log hx.ne'
 convert hl.sub hl2 using 1 <;> first | rfl | field_simp;ring

theorem dg {x:ℝ}(hx:0<x)(h1:x<1):x^2<1:=by
 nlinarith only [mul_pos (sub_pos.mpr h1) (show 0<1+x by linarith)]

theorem derivR (a b:ℝ){x:ℝ}(hx:0<x)(h1:x<1):HasDerivAt (R a b) (Rp a b x) x:=by
 have h0:=sq_pos_of_pos hx
 have hu:=dg hx h1
 have hh:HasDerivAt (fun u:ℝ=>Real.binEntropy (u^2)) (slp (x^2)*(2*x)) x:=by
   simpa only [Function.comp_def] using (hder h0 hu).comp x (sqDer x)
 have hl:HasDerivAt (fun u:ℝ=>a*u+b) a x:=by
   convert (((hasDerivAt_id x).const_mul a).add_const b) using 1 <;> simp
 convert (hh.div_const 2).sub (hl.mul (hder hx h1)) using 1 <;> try rfl
 unfold Rp;ring

theorem derivRp (a b:ℝ){x:ℝ}(hx:0<x)(h1:x<1):HasDerivAt (Rp a b) (Rpp a b x) x:=by
 have h0:=sq_pos_of_pos hx
 have hu:=dg hx h1
 have hh:HasDerivAt (fun u:ℝ=>slp (u^2)) ((-(1/(x^2*(1-x^2))))*(2*x)) x:=by
   simpa only [Function.comp_def] using (slp_deriv h0 hu).comp x (sqDer x)
 have hl:HasDerivAt (fun u:ℝ=>a*u+b) a x:=by
   convert (((hasDerivAt_id x).const_mul a).add_const b) using 1 <;> simp
 convert (((hasDerivAt_id x).mul hh).sub ((hder hx h1).const_mul a)).sub (hl.mul (slp_deriv hx h1)) using 1 <;> try rfl
 unfold Rpp
 have h1x:1-x≠0:=ne_of_gt (sub_pos.mpr h1)
 have h1x2:1-x^2≠0:=ne_of_gt (sub_pos.mpr hu)
 simp only [id_eq]; field_simp [h1x,h1x2,hx.ne'];ring

theorem exact_tangency {q:ℝ} (hq:0<q)(h1:q<1):
    R (AA q) (BB q) q=0 ∧ Rp (AA q) (BB q) q=0:=by
  have hh:= (Real.binEntropy_pos hq h1).ne'
  have hL:2*lam q*Real.binEntropy q=Real.binEntropy (q^2):=by
    unfold lam;field_simp
  have hA:AA q*Real.binEntropy q=q*slp (q^2)-lam q*slp q:=by
    unfold AA;field_simp
  unfold R Rp BB
  constructor <;> linarith

/-- Generic convex critical point argument from checked elementary derivatives.
No implicit existence of a maximizing q is used. -/
theorem critical_nonneg {f g gg:ℝ→ℝ}{l u q:ℝ} (hq:q∈Set.Icc l u)
    (hf:∀x∈Set.Icc l u, HasDerivAt f (g x) x)
    (hg:∀x∈Set.Icc l u, HasDerivAt g (gg x) x)
    (hgg:∀x∈Set.Icc l u,0≤gg x) (he:f q=0)(he':g q=0)
    {x:ℝ}(hx:x∈Set.Icc l u):0≤f x:=by
  have cs:ConvexOn ℝ (Set.Icc l u) f:=convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc l u)
    (fun y hy=>(hf y hy).continuousAt.continuousWithinAt)
    (fun y hy=>(hf y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy=>(hg y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy=>hgg y (interior_subset hy))
  have hq':HasDerivAt f 0 q:=he' ▸ hf q hq
  rcases lt_trichotomy q x with h|h|h
  · have h0:=cs.le_slope_of_hasDerivAt hq hx h hq'
    rw [slope_def_field,he,sub_zero] at h0
    simpa using (le_div_iff₀ (sub_pos.mpr h)).mp h0
  · rw [←h,he]
  · have h0:=cs.slope_le_of_hasDerivAt hx hq h hq'
    rw [slope_def_field,he,zero_sub] at h0
    have hz := (div_le_iff₀ (sub_pos.mpr h)).mp h0
    simp only [zero_mul] at hz
    linarith
#print axioms derivRp
#print axioms critical_nonneg
end FranklMaxCert.Reveal
