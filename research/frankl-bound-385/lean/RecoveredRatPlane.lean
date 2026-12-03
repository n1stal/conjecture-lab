import RecoveredProfileBounds
open scoped BigOperators
open Real
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
namespace FranklRecovery.Features
open FranklEntropy Scalar
structure RPlane where
  a:ℚ
  b:ℚ
  rho:ℚ
  u:ℚ
  v:ℚ
  kap:ℚ
  low:ℚ
  high:ℚ
  mean:ℚ
  deriving Repr
structure REndpoint where
  ew:ℚ
  lw:ℚ
  uw:ℚ
  vw:ℚ
  uc:ℚ
  vc:ℚ
  flow:Fin 14→ℚ

def RPlane.toReal (p:RPlane):Plane :=
  ⟨p.a,p.b,p.rho,p.u,p.v,p.kap,p.low,p.high,p.mean⟩
def REndpoint.toReal (c:REndpoint):Endpoint :=
  ⟨c.ew,c.lw,c.uw,c.vw,c.uc,c.vc,fun i=>c.flow i⟩

def LAM:ℚ:=275413261/100000000
def MU:ℚ:=1925267403/500000000
def S0:ℚ:=123/200
def Z0:ℚ:=11/50
def MR:ℚ:=123423/200000
def QL:ℚ:=162355864102/10^12
def QH:ℚ:=162355864103/10^12

def RPlane.coeff (P:RPlane)(c:REndpoint):Fin 25→ℚ:=
  let w:=LAM+P.rho
  let H:=MU-P.rho+c.lw/2
  fun i=>Fin.addCases (m:=11) (n:=14) (motive:=fun _=>ℚ) (![
    w*QH*P.a*P.b-P.rho*QL*P.u^2-H*P.v^2+P.kap*Z0+P.low*P.a-P.high*P.b-P.mean*S0-c.uc-c.vc,
    P.mean,
    LAM*(2*S0-1)-2*MU*(MR-S0)-P.kap,
    -w*QH*(P.a+P.b)-P.low+P.high,
    w*P.a,
    c.ew,c.lw,2*P.rho*QL*P.u,2*H*P.v,c.uw,c.vw]:Fin 11→ℚ) c.flow i

theorem RPlane.coeff_cast (P:RPlane)(c:REndpoint)(i:Fin 25):
    (P.coeff c i:ℝ)=P.toReal.coeff c.toReal i:=by
  refine Fin.addCases (m:=11) (n:=14)
    (motive:=fun i=>(P.coeff c i:ℝ)=P.toReal.coeff c.toReal i) (fun i=>?_) (fun i=>?_) i
  · simp only [RPlane.coeff,Plane.coeff,Fin.addCases_left]
    fin_cases i <;> simp [RPlane.toReal,REndpoint.toReal] <;>
      norm_num [LAM,MU,S0,Z0,MR,QL,QH,lam,mu,s0,z0,m,q,Qlo,Qhi]
  · simp only [RPlane.coeff,Plane.coeff,Fin.addCases_right,REndpoint.toReal]

def coeffCheck (P:RPlane)(c:REndpoint)(C:Row):Bool:=
  (List.ofFn (fun i:Fin 25=>decide ((C i).lo≤(coefficientScale:ℚ)*P.coeff c i ∧
      (coefficientScale:ℚ)*P.coeff c i≤(C i).hi))).all id

theorem coeffCheck_sound (P:RPlane)(c:REndpoint)(C:Row)(h:coeffCheck P c C=true):
    rowMem C (P.toReal.coeff c.toReal) coefficientScale:=by
  intro i
  have H:decide ((C i).lo≤(coefficientScale:ℚ)*P.coeff c i ∧
      (coefficientScale:ℚ)*P.coeff c i≤(C i).hi)=true:=by
    unfold coeffCheck at h
    rw [List.all_eq_true] at h
    exact h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have H':=(of_decide_eq_true H)
  unfold IntBox.mem
  rw [←P.coeff_cast c i]
  exact ⟨by exact_mod_cast H'.1,by exact_mod_cast H'.2⟩

def planeGuards (P:RPlane)(c:REndpoint):Bool:=
  decide (0≤P.a ∧ P.a<P.b ∧ P.b≤1 ∧ 0≤P.rho ∧ P.rho≤MU ∧
    0≤P.kap ∧ 0≤P.low ∧ 0≤P.high ∧ |P.mean|≤100 ∧ 0≤c.lw)

theorem planeGuards_sound (P:RPlane)(c:REndpoint)(h:planeGuards P c=true):
    let p:=P.toReal
    let e:=c.toReal
    0≤p.a ∧ p.a<p.b ∧ p.b≤1 ∧ 0≤p.rho ∧ p.rho≤mu ∧
    0≤p.kap ∧ 0≤p.low ∧ 0≤p.high ∧ |p.mean|≤100 ∧ 0≤e.lw:=by
  have H:=of_decide_eq_true h
  dsimp [RPlane.toReal,REndpoint.toReal]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast H.1
  · exact_mod_cast H.2.1
  · exact_mod_cast H.2.2.1
  · exact_mod_cast H.2.2.2.1
  · have E:(MU:ℝ)=mu:=by norm_num [MU,mu]
    rw [←E]
    exact_mod_cast H.2.2.2.2.1
  · exact_mod_cast H.2.2.2.2.2.1
  · exact_mod_cast H.2.2.2.2.2.2.1
  · exact_mod_cast H.2.2.2.2.2.2.2.1
  · exact_mod_cast H.2.2.2.2.2.2.2.2.1
  · exact_mod_cast H.2.2.2.2.2.2.2.2.2

#print axioms RPlane.coeff_cast
#print axioms coeffCheck_sound
#print axioms planeGuards_sound
end FranklRecovery.Features
