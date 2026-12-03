import RecoveredFeatureDefs
import RecoveredRankFlow
open scoped BigOperators
open Real Set
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2500000
namespace FranklRecovery.Features
open FranklEntropy Scalar
def hingeAnchorRaw:Fin 12→ℤ := ![10,20,30,40,50,55,60,65,70,75,80,90]
def probes (x:ℝ):Fin 14→ℝ := fun j=>
  if hj:j.val<12 then max 0 (x-(hingeAnchorRaw ⟨j.val,hj⟩:ℝ)/100) else
    if j.val=12 then Real.log 2-binEntropy x else x^2
def features (x:ℝ):Fin 25→ℝ :=
  fun i=>Fin.addCases (m:=11) (n:=14) (motive:=fun _=>ℝ) (![1,x,binEntropy x,ph x,d x,early x,late x,T x,amp x,x*(1-x),kArc x]:Fin 11→ℝ)
    (probes x) i
structure Profile where
  s:ℝ
  e:ℝ
  p:ℝ
  d:ℝ
  early:ℝ
  late:ℝ
  knot:ℝ
  amp:ℝ
  du:ℝ
  kv:ℝ
  probes:Fin 14→ℝ
  defect:ℝ
def Profile.vec (X:Profile):Fin 25→ℝ:=
  fun i=>Fin.addCases (m:=11) (n:=14) (motive:=fun _=>ℝ) (![1,X.s,X.e,X.p,X.d,X.early,X.late,X.knot,X.amp,X.du,X.kv]:Fin 11→ℝ) X.probes i
def expect {A:Type}[Fintype A](R:Law A)(x:A→ℝ)(f:ℝ→ℝ):ℝ:=∑a,R.mass a*f (x a)
def actualProfile {A:Type}[Fintype A](R:Law A)(x:A→ℝ):Profile where
  s:=expect R x id
  e:=expect R x binEntropy
  p:=expect R x ph
  d:=expect R x d
  early:=expect R x early
  late:=expect R x late
  knot:=expect R x T
  amp:=expect R x amp
  du:=expect R x (fun x=>x*(1-x))
  kv:=expect R x kArc
  probes j:=expect R x (fun x=>probes x j)
  defect:=∑a,∑b,R.mass a*R.mass b*entropyDefect (x a) (x b)
theorem profile_vec_expect {A:Type}[Fintype A](R:Law A)(x:A→ℝ)(i:Fin 25):
    (actualProfile R x).vec i=expect R x (fun x=>features x i):=by
  refine Fin.addCases (m:=11) (n:=14) (motive:=fun i=>(actualProfile R x).vec i=expect R x (fun x=>features x i)) (fun i=>?_) (fun i=>?_) i
  · simp only [Profile.vec,features,Fin.addCases_left,actualProfile]
    fin_cases i <;> simp [expect,R.total]
  · simp only [Profile.vec,features,Fin.addCases_right,actualProfile]
def lam:ℝ:=275413261/100000000
def mu:ℝ:=1925267403/500000000
def s0:ℝ:=123/200
def z0:ℝ:=11/50
def eps:ℝ:=1/10^9
def Qlo:ℝ:=162355864102/10^12
def Qhi:ℝ:=162355864103/10^12
def Profile.base (X:Profile):ℝ:=
  lam*((2*X.s-1)*X.e-X.defect)+
    mu*(max (X.amp^2) (Q*X.knot^2-X.defect)-2*(m-X.s)*X.e)
structure Endpoint where
  ew:ℝ
  lw:ℝ
  uw:ℝ
  vw:ℝ
  uc:ℝ
  vc:ℝ
  flow:Fin 14→ℝ
def Endpoint.score (c:Endpoint)(X:Profile):ℝ:=
  X.base+c.ew*X.early+c.lw*(X.late+X.amp^2/2)+
    c.uw*X.du+c.vw*X.kv-c.uc-c.vc+∑j,c.flow j*X.probes j
structure Plane where
  a:ℝ
  b:ℝ
  rho:ℝ
  u:ℝ
  v:ℝ
  kap:ℝ
  low:ℝ
  high:ℝ
  mean:ℝ
def Plane.coeff (P:Plane)(c:Endpoint):Fin 25→ℝ:=
  let w:=lam+P.rho
  let H:=mu-P.rho+c.lw/2
  fun i=>Fin.addCases (m:=11) (n:=14) (motive:=fun _=>ℝ) (![
    w*Qhi*P.a*P.b-P.rho*Qlo*P.u^2-H*P.v^2+P.kap*z0+P.low*P.a-P.high*P.b-P.mean*s0-c.uc-c.vc,
    P.mean,
    lam*(2*s0-1)-2*mu*(m-s0)-P.kap,
    -w*Qhi*(P.a+P.b)-P.low+P.high,
    w*P.a,
    c.ew,c.lw,2*P.rho*Qlo*P.u,2*H*P.v,c.uw,c.vw]:Fin 11→ℝ) c.flow i
def Plane.value (P:Plane)(c:Endpoint)(X:Profile):ℝ:=
  ∑i:Fin 25,P.coeff c i*X.vec i
theorem plane_expansion (P:Plane)(c:Endpoint)(X:Profile):
    P.value c X =
      -(lam+P.rho)*(Qhi*((P.a+P.b)*X.p-P.a*P.b)-P.a*X.d)
      +(lam*(2*s0-1)-2*mu*(m-s0))*X.e
      +P.rho*Qlo*(2*P.u*X.knot-P.u^2)
      +(mu-P.rho+c.lw/2)*(2*P.v*X.amp-P.v^2)
      +c.ew*X.early+c.lw*X.late+c.uw*X.du+c.vw*X.kv-c.uc-c.vc
      +P.kap*(z0-X.e)+P.low*(P.a-X.p)+P.high*(X.p-P.b)+P.mean*(X.s-s0)
      +∑j,c.flow j*X.probes j:=by
  unfold Plane.value
  change (∑i:Fin (11+14),P.coeff c i*X.vec i)=_
  rw [Fin.sum_univ_add]
  simp only [Plane.coeff,Profile.vec,Fin.addCases_left,Fin.addCases_right]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_one,Matrix.cons_val_zero,Matrix.cons_val_succ]
  ring
theorem plane_sound (P:Plane)(c:Endpoint)(X:Profile)
    (hρ:0≤P.rho ∧ P.rho≤mu)(hlw:0≤c.lw)
    (ha:P.a≤X.p)(hb:X.p≤P.b)(he:z0≤X.e)(he1:X.e≤1)(he0:0≤X.e)
    (hkap:0≤P.kap)(hlo:0≤P.low)(hhi:0≤P.high)
    (hQlo:0≤Qlo ∧ Qlo≤Q)(_hQhi:Q≤Qhi)
    (hD:X.defect≤Qhi*((P.a+P.b)*X.p-P.a*P.b)-P.a*X.d)
    (hs:|X.s-s0|≤eps)(hmn:|P.mean|≤100):
    P.value c X-1/1000000≤c.score X:=by
  let w:=lam+P.rho
  let H:=mu-P.rho+c.lw/2
  have hw:0≤w:=by unfold w lam;linarith [hρ.1]
  have hH:0≤H:=by unfold H;linarith [hρ.2]
  have hν:0≤mu-P.rho:=sub_nonneg.mpr hρ.2
  have ht1:=mul_le_mul_of_nonneg_left (le_max_left (X.amp^2) (Q*X.knot^2-X.defect)) hν
  have ht2:=mul_le_mul_of_nonneg_left (le_max_right (X.amp^2) (Q*X.knot^2-X.defect)) hρ.1
  have hD' := mul_le_mul_of_nonneg_left hD hw
  have hT: P.rho*Qlo*(2*P.u*X.knot-P.u^2)≤P.rho*Q*X.knot^2:=by
    have hbnd:Qlo*(2*P.u*X.knot-P.u^2)≤Q*X.knot^2:=by
      calc
        _≤Qlo*X.knot^2:=by nlinarith only [mul_nonneg hQlo.1 (sq_nonneg (P.u-X.knot))]
        _≤_:=mul_le_mul_of_nonneg_right hQlo.2 (sq_nonneg _)
    nlinarith only [mul_le_mul_of_nonneg_left hbnd hρ.1]
  have hB: H*(2*P.v*X.amp-P.v^2)≤H*X.amp^2:=by
    nlinarith only [mul_nonneg hH (sq_nonneg (P.v-X.amp))]
  have h1:=mul_nonpos_of_nonneg_of_nonpos hkap (sub_nonpos.mpr he)
  have h2:=mul_nonpos_of_nonneg_of_nonpos hlo (sub_nonpos.mpr ha)
  have h3:=mul_nonpos_of_nonneg_of_nonpos hhi (sub_nonpos.mpr hb)
  have hsabs:=abs_le.mp hs
  have hM: P.mean*(X.s-s0)≤100*eps:=by
    calc
      _≤|P.mean*(X.s-s0)|:=le_abs_self _
      _=|P.mean| * |X.s-s0|:=abs_mul _ _
      _≤_:=mul_le_mul hmn hs (abs_nonneg _) (by norm_num)
  have hn: 0≤2*(lam+mu):=by norm_num [lam,mu]
  have hse: (2*(lam+mu))*(X.s-s0)*X.e≥-2*(lam+mu)*eps:=by
    have H0:=mul_le_mul_of_nonneg_right hsabs.1 he0
    have H1:=mul_le_mul_of_nonneg_left he1 (show 0≤eps by norm_num [eps])
    have H2: -eps≤(X.s-s0)*X.e:=by linarith only [H0,H1]
    have H3:=mul_le_mul_of_nonneg_left H2 hn
    linarith only [H3]
  have herr: (100+2*(lam+mu))*eps≤1/1000000:=by norm_num [lam,mu,eps]
  rw [plane_expansion]
  unfold Endpoint.score Profile.base
  unfold H at hB
  unfold w at hD'
  nlinarith only [ht1,ht2,hD',hT,hB,h1,h2,h3,hM,hse,herr]
#print axioms profile_vec_expect
#print axioms plane_sound
end FranklRecovery.Features

