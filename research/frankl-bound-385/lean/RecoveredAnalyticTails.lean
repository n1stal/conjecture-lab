import RecoveredDiagonal
noncomputable section
open Real
namespace FranklRecovery.Scalar
set_option linter.unusedSimpArgs false
def clipped(x:ℝ):ℝ:=min (sqrt (x*binEntropy x)) (3/2*binEntropy x)
def Gate(x:ℝ):Prop:=0≤W x ∧ DX x≤(x/4+7/25*binEntropy x)*binEntropy x ∧
  sqrt (13/2*DX x)≤clipped x/(2*sqrt (167/200))+sqrt (111/40*q*binEntropy (u x))

theorem entropy_dyadic (k:ℕ){p:ℝ}(p0:0≤p)(p1:p≤1)
    (hd:p≤((2:ℝ)^k)⁻¹): (k:ℝ)*log 2*p≤binEntropy p:=by
  rcases p0.eq_or_lt with a|a
  · subst p;simp
  have lb:=Real.log_le_log a hd
  rw [Real.log_inv,Real.log_pow] at lb
  have rb:=mul_le_mul_of_nonneg_right lb a.le
  have ln:log (1-p)≤0:=Real.log_nonpos (sub_nonneg.mpr p1) (by linarith)
  have w:=mul_nonneg (sub_nonneg.mpr p1) (neg_nonneg.mpr ln)
  unfold Real.binEntropy
  simp only [log_inv]
  linarith

theorem u_bounds_poly {x:ℝ}(x0:0≤x)(x1:x≤1):
    x^2≤u x ∧ u x≤(3/2)*x^2:=by
  rw [u_poly]
  have b: (1-x)^2 ≤1:=by nlinarith only [mul_nonneg x0 (sub_nonneg.mpr x1),x0]
  have t:=mul_le_mul_of_nonneg_left b tau_guard.nonneg
  have T:tau≤1/2:=by norm_num [tau]
  constructor
  · nlinarith only [mul_nonneg (sq_nonneg x) (mul_nonneg tau_guard.nonneg (sq_nonneg (1-x)))]
  · have c:1+tau*(1-x)^2≤3/2:=by linarith
    simpa [mul_comm] using mul_le_mul_of_nonneg_left c (sq_nonneg x)

theorem clipped_nonneg {x:ℝ}(x0:0≤x)(x1:x≤1):0≤clipped x:=
  le_min (sqrt_nonneg _) (mul_nonneg (by norm_num) (binEntropy_nonneg x0 x1))
theorem gate_left {x:ℝ}(x0:0≤x)(hx:x≤1/16):Gate x:=by
  have x1:x≤1:=by linarith
  have D:=DX_le_sq x0 x1
  obtain ⟨u0,u1⟩:=u_unit x0 x1
  obtain ⟨lo,hi⟩:=u_bounds_poly x0 x1
  have hs:=entropy_dyadic 4 x0 x1 (by norm_num;exact hx)
  have xw:=entropy_dyadic 7 u0 u1 (by
    norm_num
    nlinarith only [hi,mul_nonneg (sub_nonneg.mpr hx) (show 0≤1/16+x by linarith)])
  have L:69/100≤log (2:ℝ):=by linarith [FranklMaxCert.log_two_20digits.1]
  have hx':64/25*x≤binEntropy x:=by
    norm_num at hs
    nlinarith only [hs,mul_le_mul_of_nonneg_right L x0,x0]
  have hu:24/5*x^2≤binEntropy (u x):=by
    norm_num at xw
    nlinarith only [xw,mul_le_mul_of_nonneg_right L u0,lo,sq_nonneg x]
  have h0:=binEntropy_nonneg x0 x1
  have k1:(q*(24/5))*x^2≤q*binEntropy (u x):=by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hu q_pos.le
  change 0≤W x ∧ _ ∧ _
  refine ⟨?_,?_,?_⟩
  · unfold W
    unfold q at k1 ⊢
    nlinarith only [k1,D,sq_nonneg x]
  · have HH:=mul_le_mul hx' hx' (mul_nonneg (by norm_num) x0) h0
    nlinarith only [D,HH,mul_nonneg x0 h0]
  · have a:8/5*x≤sqrt (x*binEntropy x):= by
      apply Real.le_sqrt_of_sq_le
      nlinarith only [mul_le_mul_of_nonneg_left hx' x0]
    have cm:8/5*x≤clipped x:=le_min a (by linarith)
    have sr:sqrt (167/200:ℝ)≤1:= by
      apply sqrt_le_iff.mpr
      norm_num
    have srpos:0<sqrt (167/200:ℝ):=sqrt_pos.mpr (by norm_num)
    have cp:4/5*x≤clipped x/(2*sqrt (167/200)):=by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [cm,mul_le_mul_of_nonneg_left sr x0]
    have cu:7/4*x≤sqrt (111/40*q*binEntropy (u x)):=by
      apply Real.le_sqrt_of_sq_le
      unfold q at k1 ⊢
      nlinarith only [k1,sq_nonneg x]
    have up:sqrt (13/2*DX x)≤51/20*x:=by
      apply sqrt_le_iff.mpr
      exact ⟨by positivity,by nlinarith only [D,sq_nonneg x]⟩
    linarith only [cp,cu,up]

theorem gate_right {x:ℝ}(hx:4095/4096≤x)(x1:x≤1):Gate x:=by
  let y:ℝ:=1-x
  have x0:0≤x:=by linarith
  have y0:0≤y:=sub_nonneg.mpr x1
  have ylo:y≤1/4096:=by dsimp [y];linarith
  have y1:y≤1:=by linarith
  have L:0≤log (2:ℝ):=log_nonneg (by norm_num)
  have hY:=entropy_dyadic 12 y0 y1 (by norm_num;exact ylo)
  have hE:12*log 2*y≤binEntropy x:=by simpa [y] using hY
  obtain ⟨u0,u1⟩:=u_unit x0 x1
  have fact:1-u x=(1+x-tau*x^2*(1-x))*y:=by
    rw [u_poly];dsimp [y];ring
  have xy:x^2≤1:=pow_le_one₀ x0 x1
  have one:1-x≤1/4096:=ylo
  have tt:tau≤1:=tau_guard.le_one
  have txy:tau*x^2*(1-x)≤1/4096:=by
    have txx:=mul_le_mul tt xy (sq_nonneg x) zero_le_one
    have c:=mul_le_mul txx one y0 (by norm_num)
    linarith
  have tx0:0≤tau*x^2*(1-x):=mul_nonneg (mul_nonneg tau_guard.nonneg (sq_nonneg x)) y0
  have d1:19/10*y≤1-u x:=by
    rw [fact]
    apply mul_le_mul_of_nonneg_right _ y0
    linarith
  have d2:1-u x≤2*y:=by
    rw [fact]
    apply mul_le_mul_of_nonneg_right _ y0
    linarith
  have e:=entropy_dyadic 11 (sub_nonneg.mpr u1) (show 1-u x≤1 by linarith)
    (by norm_num;nlinarith only [d2,ylo])
  have e':11*log 2*(1-u x)≤binEntropy (u x):=by simpa using e
  have hu:(209/10)*log 2*y≤binEntropy (u x):=by
    nlinarith only [e',mul_le_mul_of_nonneg_left d1 L]
  have D:DX x≤2*log 2*y:=DX_le_at_one x0 x1
  have E0:=binEntropy_nonneg x0 x1
  have ly:=mul_nonneg L y0
  refine ⟨?_,?_,?_⟩
  · unfold W q
    nlinarith only [D,hu,ly]
  · have p:(2/3)*binEntropy x≤x*binEntropy x:=
      mul_le_mul_of_nonneg_right (by linarith) E0
    nlinarith only [D,hE,p,sq_nonneg (binEntropy x)]
  · have a:13/2*DX x≤111/40*q*binEntropy (u x):=by
      unfold q;nlinarith only [D,hu,ly]
    exact (sqrt_le_sqrt a).trans (le_add_of_nonneg_left
      (div_nonneg (clipped_nonneg x0 x1) (by positivity)))

#print axioms gate_left
#print axioms gate_right
end FranklRecovery.Scalar
