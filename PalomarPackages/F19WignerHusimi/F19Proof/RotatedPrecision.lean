module
public import F19Proof.CoherentGaussian
public import F19Proof.PacketDefinitions
@[expose] public section
namespace F19
noncomputable section
open MeasureTheory Complex
open scoped BigOperators ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 600000

def G11 (s t:ℝ):ℝ:=s⁻¹^2*Real.cos t^2+s^2*Real.sin t^2

theorem Gdet_s (s t:ℝ)(hs:s≠0):G11 s t*G22 s t-G12 s t^2=1:=by
  have h : s⁻¹^2*s^2=1:=by rw [←mul_pow,inv_mul_cancel₀ hs,one_pow]
  calc
    _=s⁻¹^2*s^2*(Real.sin t^2+Real.cos t^2)^2 :=by unfold G11 G22 G12; ring
    _=1 :=by rw [Real.sin_sq_add_cos_sq,h]; norm_num

theorem Gtrace_s (s t:ℝ):G11 s t+G22 s t=s⁻¹^2+s^2:=by
  calc
    _=(s⁻¹^2+s^2)*(Real.sin t^2+Real.cos t^2) :=by unfold G11 G22; ring
    _=_:=by rw [Real.sin_sq_add_cos_sq,mul_one]

theorem Gpair_s (s t u:ℝ)(hs:s≠0):
    (G11 s t+G11 s u)*(G22 s t+G22 s u)-(G12 s t+G12 s u)^2=
      4+(s^2-s⁻¹^2)^2*Real.sin (u-t)^2:=by
  have h : s⁻¹^2*s^2=1:=by rw [←mul_pow,inv_mul_cancel₀ hs,one_pow]
  calc
    _=s⁻¹^2*s^2*( (Real.sin t^2+Real.cos t^2)+(Real.sin u^2+Real.cos u^2))^2+
      (s^2-s⁻¹^2)^2*(Real.sin u*Real.cos t-Real.cos u*Real.sin t)^2 :=by
        unfold G11 G22 G12; ring
    _=_:=by rw [Real.sin_sq_add_cos_sq,Real.sin_sq_add_cos_sq,h,Real.sin_sub]; norm_num

theorem param_coh_ratio (t:ℝ):
    Complex.normSq (cohA (zParam sValue t))/(zParam sValue t).re =
      (sValue+sValue⁻¹)^2/4 :=by
  have hp:=G22_pos t
  have he:=Gdet_s sValue t (by norm_num [sValue])
  have ht:=Gtrace_s sValue t
  have h : sValue⁻¹*sValue=1:=by norm_num [sValue]
  have hn : (G22 sValue t+1)^2+G12 sValue t^2 =
      G22 sValue t*(sValue+sValue⁻¹)^2:=by
    linear_combination -he+G22 sValue t*ht-2*G22 sValue t*h
  calc
    _=((G22 sValue t+1)^2+G12 sValue t^2)/(4*G22 sValue t):=by
      unfold cohA zParam
      simp [Complex.normSq_apply,Complex.div_re,Complex.div_im,Complex.add_re,Complex.add_im]
      field_simp [hp.ne']
      ring
    _=_:=by rw [hn]; field_simp [hp.ne'] <;> ring

theorem param_cross_ratio (t u:ℝ):
    Complex.normSq (meanZ (zParam sValue t) (zParam sValue u))/
      ((zParam sValue t).re*(zParam sValue u).re)=
      1+(sValue^2-sValue⁻¹^2)^2*Real.sin (u-t)^2/4:=by
  let a:=G22 sValue t
  let b:=G22 sValue u
  let c:=G12 sValue t
  let d:=G12 sValue u
  let e:=G11 sValue t
  let f:=G11 sValue u
  have ha:0<a:=G22_pos t
  have hb:0<b:=G22_pos u
  have hdet1:e*a-c^2=1:=Gdet_s _ _ (by norm_num[sValue])
  have hdet2:f*b-d^2=1:=Gdet_s _ _ (by norm_num[sValue])
  have hpair:(e+f)*(a+b)-(c+d)^2=4+(sValue^2-sValue⁻¹^2)^2*Real.sin (u-t)^2:=
    Gpair_s _ _ _ (by norm_num[sValue])
  have hnum:(a+b)^2+(d*a-c*b)^2=a*b*((e+f)*(a+b)-(c+d)^2):=by
    linear_combination -b*(a+b)*hdet1-a*(a+b)*hdet2
  calc
    _=((a+b)^2+(d*a-c*b)^2)/(4*a*b):=by
      unfold meanZ zParam
      simp [Complex.normSq_apply,Complex.star_def,Complex.div_re,Complex.div_im,
        Complex.add_re,Complex.add_im]
      change (((a⁻¹+b⁻¹)*(a⁻¹+b⁻¹)+(-(c/a)+d/b)*(-(c/a)+d/b))/(2*2))/(a⁻¹*b⁻¹)=_
      field_simp [ha.ne',hb.ne']
      ring
    _=((e+f)*(a+b)-(c+d)^2)/4:=by rw [hnum]; field_simp [ha.ne',hb.ne'] <;> ring
    _=_:=by rw [hpair]; ring

def Ls:ℝ:=(sValue+sValue⁻¹)/2
def Cpacket (t:ℝ):ℝ:=fourthRoot (1+(sValue^2-sValue⁻¹^2)^2*Real.sin t^2/4)

theorem packet_one_cross (i j:Fin 12):
    oneCrossNorm (zParam sValue (angle i)) (zParam sValue (angle j))=Cpacket (angle j-angle i):=by
  rw [oneCrossNorm_exact _ _ (zParam_pos i) (zParam_pos j),param_cross_ratio]
  rfl

theorem packet_oneN_sq (i:Fin 12):oneN (zParam sValue (angle i))^2=4*Ls:=by
  rw [oneN_sq _ (zParam_pos i),param_coh_ratio,Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (by positivity [show 0<sValue by norm_num [sValue]] : 0≤sValue+sValue⁻¹)]
  rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num:(0:ℝ)≤2)]
  unfold Ls; ring

theorem vacuum_cross : oneCrossNorm 1 1=1:=by
  rw [oneCrossNorm_exact _ _ (by norm_num) (by norm_num)]
  norm_num [meanZ,Complex.normSq_apply,Complex.star_def,Complex.div_re,Complex.div_im,fourthRoot]

theorem vacuum_oneN_sq : oneN 1^2=4:=by
  rw [oneN_sq _ (by norm_num)]
  norm_num [cohA,Complex.normSq_apply,Complex.div_re,Complex.div_im]

theorem Cpacket_nonneg (t:ℝ):0≤Cpacket t:=fourthRoot_nonneg _
theorem Ls_pos:0<Ls:=by norm_num[Ls,sValue]

end
end F19
