import RecoveredTraceClip
noncomputable section
open Real FranklEntropy
open scoped BigOperators
namespace FranklRecovery.NativeTail
open Scalar Features
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
variable {A Ω U V:Type}[Fintype A][Fintype Ω][Fintype U][Fintype V]

def incomeCoeff (s:ℝ):ℝ:=(13/2)/((1-s+9/4*z0)/(4*(167/200))+(111/40)/mu)

theorem phi_factor {x:ℝ}(x0:0≤x)(x1:x≤1):
    sqrt (111/40*q*binEntropy (u x))=sqrt (111/40)*(sqrt Q*ph x):=by
  have L:(log 2)≠0:=(log_pos (by norm_num)).ne'
  have hQ:0≤Q:=mul_nonneg q_pos.le (log_nonneg (by norm_num))
  have e:Q*(ph x)^2=q*binEntropy (u x):=by rw [ph_sq x0 x1];unfold Q;field_simp
  rw [mul_assoc,←e,sqrt_mul (by norm_num :0≤(111/40:ℝ)),sqrt_mul hQ,sqrt_sq (ph_unit x0 x1).1]

theorem aggregate_point (R:Law A)(x:A→ℝ)(x0:∀a,0≤x a)(x1:∀a,x a≤1)(hg:∀a,Gate (x a)):
  sqrt (13/2)*expect R x (fun y=>sqrt (DX y))≤
    (2*sqrt (167/200))⁻¹*expect R x clipped +
      sqrt (111/40)*(sqrt Q*(actualProfile R x).p):=by
  let C:=(2*sqrt (167/200:ℝ))⁻¹
  let B:=sqrt (111/40:ℝ)*sqrt Q
  have one(i:A):sqrt (13/2)*sqrt (DX (x i))≤C*clipped (x i)+B*ph (x i):=by
    have h:=(hg i).2.2
    rw [sqrt_mul (by norm_num :0≤(13/2:ℝ)),phi_factor (x0 i) (x1 i)] at h
    unfold B C
    convert h using 1; ring
  have h:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>mul_le_mul_of_nonneg_left (one i) (R.nonneg i))
  simp only [mul_add,Finset.sum_add_distrib,mul_left_comm (R.mass _),←Finset.mul_sum] at h
  change sqrt (13/2)*expect R x (fun y=>sqrt (DX y))≤C*expect R x clipped+B*expect R x ph at h
  simpa only [C,B,actualProfile,mul_assoc] using h

theorem actual_tail_pay (P:Law Ω)(x:Ω→Bool)(u:Ω→U)(d:Ω→V)(e:U→V)(he:d=e∘u)
    (heH:posteriorMoment P x u binEntropy≤z0)
    (hgate:∀a:U,Gate (localProb P x u a)):
  let F:=actualProfile (push P u) (localProb P x u)
  incomeCoeff ((push P x).mass false)*F.defect≤Atrace P x u d+mu*Q*F.p^2:=by
  dsimp only
  let R:=push P u
  let n:=localProb P x u
  let X:=actualProfile R n
  let s:=(push P x).mass false
  let H:=posteriorMoment P x u binEntropy
  let M:=1-s+9/4*z0
  let a:=(2*sqrt (167/200:ℝ))⁻¹
  let c:=sqrt (111/40:ℝ)
  let g:=sqrt Q*X.p
  let D:=X.defect
  let b:=expect R n clipped
  let dbar:=expect R n (fun y=>sqrt (DX y))
  let A:=Atrace P x u d
  have x0(i:U):0≤n i:=(localProb_bounds P x u i).1
  have x1(i:U):n i≤1:=(localProb_bounds P x u i).2
  have S1:s≤1:=mass_le_one _ _
  have m0:0<M:=by dsimp [M];unfold z0;linarith only [S1]
  have μ0:0<mu:=by norm_num [mu]
  have d0:0≤dbar:=Finset.sum_nonneg (fun i _=>mul_nonneg (R.nonneg i) (sqrt_nonneg _))
  have dd:D≤dbar^2:=actual_defect_square R n x0 x1
  obtain ⟨A0,clip⟩:=trace_clip P x u d e he
  change b^2≤(1-s+9/4*H)*A at clip
  change H≤z0 at heH
  have clip':b^2≤M*A:=clip.trans (mul_le_mul_of_nonneg_right (by dsimp [M];linarith only [heH]) A0)
  have pt:sqrt (13/2)*dbar≤a*b+c*g:=aggregate_point R n x0 x1 hgate
  have c2:c^2=111/40:=sq_sqrt (by norm_num)
  have a2:a^2=(4*(167/200))⁻¹:=by dsimp [a];rw [inv_pow,mul_pow,sq_sqrt (by norm_num)];norm_num
  have den:0<a^2*M+c^2/mu:=by rw [c2];positivity
  have pay:=FranklRecovery.Tail.pay m0 μ0 (show 0<(13/2:ℝ) by norm_num) d0 dd clip' pt den
  have Q0:0≤Q:=mul_nonneg q_pos.le (log_nonneg (by norm_num))
  have G:g^2=Q*X.p^2:=by unfold g;rw [mul_pow,sq_sqrt Q0]
  rw [a2,c2,G] at pay
  change incomeCoeff s*D≤A+mu*Q*X.p^2
  unfold incomeCoeff
  unfold M at pay
  rw [show (1-s+9/4*z0)/(4*(167/200))=(4*(167/200))⁻¹*(1-s+9/4*z0) by ring]
  simpa only [mul_assoc] using pay

#print axioms actual_tail_pay
end FranklRecovery.NativeTail
