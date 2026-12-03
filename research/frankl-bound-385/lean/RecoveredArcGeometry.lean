import RecoveredProjectionRanges
noncomputable section
open Real Set FranklMaxCert FranklEntropy
namespace FranklRecovery.Scalar
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1300000
def normCal(x o:ℝ):ℝ:=q*binEntropy (u x)+2*Q*ph x*((58/100)*max 0 (o-ph x))
def normSq:Regime→ℝ→ℝ
  | .base,x=>q*binEntropy (u x)
  | .linear,x=>normCal x (optLin x)
  | .calibrated,x=>normCal x 1
  | .arc,_=>Q
def patSq:Regime→ℝ→ℝ
  | .base,x=>u x
  | .linear,x=>2*x^2
  | .calibrated,_=>1/2
  | .arc,_=>1/2
theorem f_nonneg {x:ℝ}(x0:0≤x)(x1:x≤1):0≤fArc x:=by
  have y:=sub_nonneg.mpr x1
  rw [←reg_response]
  cases regime x <;> dsimp [regResponse,fBase,fCircle] <;> positivity
theorem regime_linear {x:ℝ}(e:regime x=.linear):2/5≤x ∧ x≤1/2:=by
  unfold regime at e;split at e
  next=>contradiction
  next=>split at e
        next h=>exact h
        next=>split at e <;> contradiction
theorem regime_circle {x:ℝ}(e:regime x=.calibrated ∨ regime x=.arc):1/2≤x ∧ x≤139/200:=by
  rcases e with e|e <;> unfold regime at e <;> split at e
  · contradiction
  · split at e
    next=>contradiction
    next=>split at e
          next h=>exact ⟨h.1.le,by linarith [h.2]⟩
          next=>contradiction
  · rename_i h
    exact ⟨by linarith [h.1],h.2⟩
  · split at e
    next=>contradiction
    next=>split at e <;> contradiction
theorem f_limits {x:ℝ}(x0:0≤x)(x1:x≤1):fArc x≤x ∧ fArc x≤1-x:=by
  rw [←reg_response]
  have y:=sub_nonneg.mpr x1
  have circ (p:1/2≤x)(q:x≤139/200):fCircle x≤x ∧ fCircle x≤1-x:=by
    have D:=circle_diag x0 q
    have z:=sqrt_nonneg (1/2-x^2)
    change 0≤fCircle x at z
    constructor
    · nlinarith only [D,z,x0,p,mul_nonneg (sub_nonneg.mpr p) (by linarith : 0≤x+1/2),
        sq_nonneg (fCircle x-x)]
    · nlinarith only [D,z,y,sq_nonneg (x-1/2),sq_nonneg (fCircle x-(1-x))]
  cases e:regime x with
  | base=>
    have rt:sqrt tau≤1:=sqrt_le_iff.mpr ⟨zero_le_one,by simpa using tau_guard.le_one⟩
    unfold regResponse fBase
    have b:=mul_le_mul_of_nonneg_left rt (mul_nonneg x0 y)
    constructor
    · nlinarith only [b,sq_nonneg x]
    · nlinarith only [b,sq_nonneg (1-x)]
  | linear=>exact ⟨le_rfl,by dsimp [regResponse];linarith [(regime_linear e).2]⟩
  | calibrated=>exact circ (regime_circle (Or.inl e)).1 (regime_circle (Or.inl e)).2
  | arc=>exact circ (regime_circle (Or.inr e)).1 (regime_circle (Or.inr e)).2
theorem arc_joint_unit {x y:ℝ}(x0:0≤x)(x1:x≤1)(y0:0≤y)(y1:y≤1):
    0≤x*y+fArc x*fArc y ∧ x*y+fArc x*fArc y≤1:=by
  have h:=mul_le_mul (f_limits x0 x1).2 (f_limits y0 y1).1 (f_nonneg y0 y1) (sub_nonneg.mpr x1)
  exact ⟨add_nonneg (mul_nonneg x0 y0) (mul_nonneg (f_nonneg x0 x1) (f_nonneg y0 y1)),by linarith only [h,y1]⟩
theorem karc_nonneg {x:ℝ}(x0:0≤x)(x1:x≤1):0≤kArc x:=by
  have h:=mul_le_mul (f_limits x0 x1).1 (f_limits x0 x1).2 (f_nonneg x0 x1) x0
  unfold kArc;nlinarith only [h]
theorem physical_diag {x:ℝ}(x0:0≤x):x^2+fArc x^2=patSq (regime x) x:=by
  rw [←reg_response]
  cases e:regime x with
  | base=>exact fBase_diagonal _
  | linear=>dsimp [regResponse,patSq];ring
  | calibrated=>exact circle_diag x0 (regime_circle (Or.inl e)).2
  | arc=>exact circle_diag x0 (regime_circle (Or.inr e)).2
theorem offset_nonneg {x o:ℝ}(x0:0≤x)(x1:x≤1):0≤2*Q*ph x*((58/100)*max 0 (o-ph x)):=by
  have a:0≤Q:=mul_nonneg q_pos.le (log_nonneg (by norm_num))
  have p:0≤ph x:=(ph_unit x0 x1).1
  have m:0≤max 0 (o-ph x):=le_max_left _ _
  positivity
theorem Q_ge_DX {x:ℝ}(_x0:0≤x)(_x1:x≤1)(hw:0≤W x):DX x≤Q:=by
  have a:=mul_le_mul_of_nonneg_left (Real.binEntropy_le_log_two (p:=u x)) q_pos.le
  unfold W at hw
  unfold Q
  linarith
theorem amp_sq {x:ℝ}(x0:0≤x)(x1:x≤1)(hw:0≤W x):amp x^2+DX x=normSq (regime x) x:=by
  rw [←reg_amp x0 x1]
  cases e:regime x with
  | base=>
    dsimp [regAmp,normSq]
    rw [sq_sqrt hw];unfold W;ring
  | arc=>
    dsimp [regAmp,normSq]
    rw [sq_sqrt (sub_nonneg.mpr (Q_ge_DX x0 x1 hw))]
    ring
  | calibrated=>
    dsimp [regAmp,normSq,normCal,calB]
    rw [sq_sqrt (add_nonneg hw (offset_nonneg x0 x1))]
    unfold W;ring
  | linear=>
    dsimp [regAmp,normSq,normCal,calB]
    rw [sq_sqrt (add_nonneg hw (offset_nonneg x0 x1))]
    unfold W;ring
theorem Dxy_bound {x y:ℝ}(x0:0≤x)(x1:x≤1)(y0:0≤y)(y1:y≤1):
   entropyDefect x y≤sqrt (DX x)*sqrt (DX y):=by
  have one (z:ℝ)(a:0≤z)(b:z≤1):sqrt (DX z)=sqrt 2*sqrt (entropyJ z):=by
    rw [←sqrt_mul (by norm_num)]
    congr 1
    unfold DX entropyDefect entropyJ;ring
  have H:=entropyDefect_le x0 x1 y0 y1
  rw [one x x0 x1,one y y0 y1,show sqrt 2*sqrt (entropyJ x)*(sqrt 2*sqrt (entropyJ y))=
    2*sqrt (entropyJ x)*sqrt (entropyJ y) by rw [←sq_sqrt (by norm_num : 0≤(2:ℝ))];ring_nf;norm_num]
  exact H
theorem dot_bound (p r q s:ℝ):p*q+r*s≤sqrt (p^2+r^2)*sqrt (q^2+s^2):=by
  have U:0≤p^2+r^2:=by positivity
  have V:0≤q^2+s^2:=by positivity
  rw [←sqrt_mul U]
  apply le_sqrt_of_sq_le
  nlinarith only [sq_nonneg (p*s-r*q)]
theorem dot_norm {x y:ℝ}(x0:0≤x)(x1:x≤1)(y0:0≤y)(y1:y≤1)(wx:0≤W x)(wy:0≤W y):
    amp x*amp y+sqrt (DX x)*sqrt (DX y)≤sqrt (normSq (regime x) x)*sqrt (normSq (regime y) y):=by
  have z:=dot_bound (amp x) (sqrt (DX x)) (amp y) (sqrt (DX y))
  rwa [sq_sqrt (DX_nonneg x0 x1),sq_sqrt (DX_nonneg y0 y1),amp_sq x0 x1 wx,amp_sq y0 y1 wy] at z
theorem pure_base {x y:ℝ}(x0:0≤x)(x1:x≤1)(y0:0≤y)(y1:y≤1)(wx:0≤W x)(wy:0≤W y)
    (bx:regime x=.base)(byy:regime y=.base):
    amp x*amp y+sqrt (DX x)*sqrt (DX y)≤q*binEntropy (x*y+fArc x*fArc y):=by
  have d:=dot_norm x0 x1 y0 y1 wx wy
  have s (z:ℝ)(z0:0≤z)(z1:z≤1): sqrt (q*binEntropy (u z))=sqrt Q*ph z:=by
    have R:Q*(ph z)^2=q*binEntropy (u z):=by
      rw [ph_sq z0 z1];unfold Q
      field_simp
    rw [←R,sqrt_mul (show 0≤Q from mul_nonneg q_pos.le (log_nonneg (by norm_num))),sqrt_sq (ph_unit z0 z1).1]
  rw [bx,byy] at d
  simp only [normSq,s x x0 x1,s y y0 y1] at d
  have hq:0≤Q:=mul_nonneg q_pos.le (log_nonneg (by norm_num))
  rw [←reg_response x,←reg_response y,bx,byy]
  apply d.trans
  convert base_kernel x0 x1 y0 y1 using 1
  · linear_combination ph x*ph y*(Real.sq_sqrt hq)
  · rfl
#print axioms f_limits
#print axioms amp_sq
#print axioms pure_base
end FranklRecovery.Scalar
