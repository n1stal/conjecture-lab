module
public import ESSOrliczLinearGeneral

@[expose] public section
namespace ESS1967
open Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 350000

/-- The corrected optimal first-power divided by square-root logarithm
gauge. The value at zero is defined without using a reciprocal. -/
def correctedOrlicz (s:ℝ):ℝ:=
  if 0<s then s/Real.sqrt (Real.log (Real.exp 1+1/s)) else 0

def orliczTailParam (D s:ℝ):ℕ:=
  ⌈16*(D+1)*Real.sqrt (Real.log (Real.exp 1+1/s))⌉₊

lemma correctedOrlicz_nonneg (s:ℝ):0≤correctedOrlicz s:=by
  unfold correctedOrlicz
  split <;> positivity

lemma orlicz_tail_param {D s:ℝ}(hD:0<D) (hs:0<s):
    let r:=orliczTailParam D s
    8≤r ∧
    D*orliczGaussianErr r≤(s/((r:ℝ)+3))/2 ∧
    correctedOrlicz s≤(16*(D+1)+4)*(s/((r:ℝ)+3)):=by
  let L:=Real.log (Real.exp 1+1/s)
  let u:=Real.sqrt L
  let w:=16*(D+1)*u
  let r:=orliczTailParam D s
  have hL:1≤L:=by
    dsimp [L]
    have h:=Real.log_le_log (Real.exp_pos 1)
      (show Real.exp 1≤Real.exp 1+1/s by linarith [show 0 < 1/s by positivity])
    simpa only [Real.log_exp] using h
  have hu:1≤u:=by
    dsimp [u]
    rw [←Real.sqrt_one]
    exact Real.sqrt_le_sqrt hL
  have hu0:0<u:=by linarith
  have hu2:u^2=L:=Real.sq_sqrt (by linarith)
  have hw:0<w:=by dsimp [w]; positivity
  have hlo:w≤(r:ℝ):=Nat.le_ceil _
  have hhi:(r:ℝ)<w+1:=Nat.ceil_lt_add_one hw.le
  have hr:8≤r:=by
    have h1:16≤w:=by
      dsimp [w]
      nlinarith [mul_nonneg hD.le (sub_nonneg.mpr hu)]
    exact_mod_cast (show (8:ℝ)≤r by linarith)
  let v:ℝ:=(r:ℝ)+3
  have hv:0<v:=by dsimp [v]; positivity
  have hbound:v≤(16*(D+1)+4)*u:=by
    change (r:ℝ)+3≤(16*(D+1)+4)*u
    change (r:ℝ)<16*(D+1)*u+1 at hhi
    nlinarith
  have hsquare:w^2/16≥L+2*D:=by
    dsimp [w]
    have h1:16*(D+1)^2≥1+2*D:=by nlinarith [sq_nonneg D]
    have h2:=mul_le_mul_of_nonneg_right h1 (show 0≤L by linarith)
    have h3:2*D≤2*D*L:=by nlinarith [mul_nonneg hD.le (sub_nonneg.mpr hL)]
    calc
      _=16*(D+1)^2*L:=by rw [←hu2]; ring
      _≥(1+2*D)*L:=h2
      _≥L+2*D:=by linarith
  have hr2:(r:ℝ)^2/16≥L+2*D:=by
    nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (show 0≤(r:ℝ)+w by positivity)]
  have hdec:Real.exp (-((r:ℝ)^2/16))≤Real.exp (-L)*Real.exp (-2*D):=by
    rw [←Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hLexp:Real.exp (-L)≤s:=by
    dsimp [L]
    rw [Real.exp_neg,Real.exp_log (by positivity)]
    have h1:0<Real.exp 1+1/s:=by positivity
    rw [←one_div]
    apply (div_le_iff₀ h1).2
    have he:s*(1/s)=1:=by field_simp
    nlinarith [mul_nonneg hs.le (Real.exp_pos 1).le]
  have hDexp:D*Real.exp (-2*D)≤1/2:=by
    have he:0<Real.exp (2*D):=Real.exp_pos _
    have h:=Real.add_one_le_exp (2*D)
    rw [show -2*D=-(2*D) by ring,Real.exp_neg,←div_eq_mul_inv]
    apply (div_le_iff₀ he).2
    linarith
  have hsmall:D*Real.exp (-((r:ℝ)^2/16))≤s/2:=calc
    _≤D*(Real.exp (-L)*Real.exp (-2*D)):=mul_le_mul_of_nonneg_left hdec hD.le
    _=Real.exp (-L)*(D*Real.exp (-2*D)):=by ring
    _≤s*(1/2):=mul_le_mul hLexp hDexp (by positivity) hs.le
    _=_:=by ring
  change 8≤r ∧ D*(Real.exp (-((r:ℝ)^2/16))/v)≤(s/v)/2 ∧
    correctedOrlicz s≤(16*(D+1)+4)*(s/v)
  refine ⟨hr,?_,?_⟩
  · have h:=div_le_div_of_nonneg_right hsmall hv.le
    linarith only [h,show D*(Real.exp (-((r:ℝ)^2/16))/v)=
      D*Real.exp (-((r:ℝ)^2/16))/v by ring,
      show (s/v)/2=(s/2)/v by ring]
  · rw [correctedOrlicz,ite_eq_left hs]
    change s/u≤(16*(D+1)+4)*(s/v)
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ hu0 hv).2
    have hh:=mul_le_mul_of_nonneg_right hbound hs.le
    linarith only [hh,show s*v=v*s by ring,
      show (16*(D+1)+4)*s*u=((16*(D+1)+4)*u)*s by ring]

#print axioms correctedOrlicz_nonneg
#print axioms orlicz_tail_param
end
end ESS1967
