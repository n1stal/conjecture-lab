import FranklMaxAdaptiveKernel
import EntropyGramWF
noncomputable section
open Real
namespace FranklRecovery.Scalar
open FranklMaxCert FranklEntropy
def tau:ℝ:=198629907/400000000
def q:ℝ:=23423/100000
def m:ℝ:=(1+q)/2
def Q:ℝ:=q*Real.log 2
def u (x:ℝ):ℝ:=Psi.g tau x
def fBase (x:ℝ):ℝ:=x*(1-x)*Real.sqrt tau
def ph (x:ℝ):ℝ:=Psi.psi tau x/Real.sqrt (Real.log 2)
def DX (x:ℝ):ℝ:=entropyDefect x x
def W (x:ℝ):ℝ:=q*Real.binEntropy (u x)-DX x
def d (x:ℝ):ℝ:=W x/ph x
def fCircle (x:ℝ):ℝ:=Real.sqrt (1/2-x^2)
def fCal (x:ℝ):ℝ:=if 2/5≤x ∧ x≤1/2 then x else
  if 1/2<x ∧ x≤67/100 then fCircle x else fBase x
def fArc (x:ℝ):ℝ:=if 57/100≤x ∧ x≤139/200 then fCircle x else fCal x
def bump (x:ℝ):ℝ:=(58/100)*max 0
  (Real.sqrt (Real.binEntropy (x^2+(fCal x)^2)/Real.log 2)-ph x)
def amp (x:ℝ):ℝ:=if 57/100≤x ∧ x≤139/200 then Real.sqrt (Q-DX x)
  else Real.sqrt (W x+2*Q*ph x*bump x)
def kArc (x:ℝ):ℝ:=x*(1-x)-(fArc x)^2

theorem tau_guard : Adaptive.Guard tau := by
  refine ⟨by norm_num [tau],by norm_num [tau],(173/250:ℝ),by norm_num,by norm_num,?_,?_⟩
  · exact (tauBox1 (s:=0) (t:=0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  · intro x y hx hx' hy hy'
    have H:=(tauBox1 hx hx' hy hy').1
    unfold tau
    linarith only [H]
theorem q_pos : 0<q:=by norm_num [q]
theorem twoM : 2*m-1=q:=by unfold m;ring

theorem u_unit {x:ℝ}(x0:0≤x)(x1:x≤1): 0≤u x ∧ u x≤1 :=by
  rcases x0.eq_or_lt with e|h0
  · subst x;simp [u,Psi.g]
  rcases x1.eq_or_lt with e|h1
  · subst x;simp [u,Psi.g]
  obtain ⟨a,b,_⟩:=Psi.g_bounds tau_guard.nonneg tau_guard.le_one h0 h1
  exact ⟨a.le,b.le⟩

theorem ph_sq {x:ℝ}(x0:0≤x)(x1:x≤1):
    ph x^2=Real.binEntropy (u x)/Real.log 2 := by
  have L:0<Real.log 2:=Real.log_pos (by norm_num)
  change (Real.sqrt (Real.binEntropy (u x))/Real.sqrt (Real.log 2))^2=_
  rw [div_pow, Real.sq_sqrt (Real.binEntropy_nonneg (u_unit x0 x1).1 (u_unit x0 x1).2),
    Real.sq_sqrt L.le]

theorem ph_unit {x:ℝ}(x0:0≤x)(x1:x≤1):0≤ph x ∧ ph x≤1 :=by
  constructor
  · exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · have L:0<Real.log 2:=Real.log_pos (by norm_num)
    have Z:=ph_sq x0 x1
    have Y:Real.binEntropy (u x)/Real.log 2≤1:= (div_le_one L).mpr Real.binEntropy_le_log_two
    nlinarith only [Z,Y,sq_nonneg (ph x-1)]

/-- True entropy product minorant for the fixed rational baseline perturbation. -/
theorem base_kernel {x y:ℝ}(x0:0≤x)(x1:x≤1)(y0:0≤y)(y1:y≤1):
  Q*ph x*ph y ≤ q*Real.binEntropy (x*y+fBase x*fBase y) := by
  have H:=Adaptive.kernel tau_guard x0 x1 y0 y1
  have E:Adaptive.r tau x y=x*y+fBase x*fBase y := by
    unfold Adaptive.r fBase
    have B:=Real.sq_sqrt tau_guard.nonneg
    linear_combination -(x*y*(1-x)*(1-y))*B
  rw [E] at H
  have L:0<Real.log 2:=Real.log_pos (by norm_num)
  have T:Real.sqrt (Real.log 2)≠0 := (Real.sqrt_pos.mpr L).ne'
  have hq:=mul_le_mul_of_nonneg_left H q_pos.le
  convert hq using 1
  unfold Q ph
  field_simp
  rw [Real.sq_sqrt L.le]
  ring
#print axioms ph_unit
#print axioms base_kernel
end FranklRecovery.Scalar
