import RecoveredKnotCheck
import RecoveredArcGeometry
import RecoveredActualTailPayment
import EntropyAdaptiveLowerWF
noncomputable section
open Real FranklEntropy
namespace FranklRecovery.Native
open Scalar Features
set_option linter.unusedSimpArgs false
theorem base_limits {x:ℝ}(x0:0≤x)(x1:x≤1):0≤fBase x ∧ fBase x≤x ∧ fBase x≤1-x:=by
  have y:=sub_nonneg.mpr x1
  have r:sqrt tau≤1:=sqrt_le_iff.mpr ⟨zero_le_one,by simpa using tau_guard.le_one⟩
  have t:=mul_le_mul_of_nonneg_left r (mul_nonneg x0 y)
  unfold fBase
  exact ⟨by positivity,by nlinarith only [t,sq_nonneg x],by nlinarith only [t,sq_nonneg (1-x)]⟩
def DBase:Perturbation where
  f:=fBase
  nonneg _ x0 x1:=(base_limits x0 x1).1
  le_self _ x0 x1:=(base_limits x0 x1).2.1
  le_compl _ x0 x1:=(base_limits x0 x1).2.2
def DKnot:Perturbation where
  f:=fT
  nonneg _ x0 x1:=(Knot.actual_good x0 x1).f0
  le_self _ x0 x1:=(Knot.actual_good x0 x1).fx
  le_compl _ x0 x1:=(Knot.actual_good x0 x1).fy
def DArc:Perturbation where
  f:=fArc
  nonneg _ x0 x1:=f_nonneg x0 x1
  le_self _ x0 x1:=(f_limits x0 x1).1
  le_compl _ x0 x1:=(f_limits x0 x1).2
theorem baseline (x y:ℝ)(x0:0≤x)(x1:x≤1)(y0:0≤y)(y1:y≤1):
    Q*ph x*ph y≤q*binEntropy (adaptiveZero DBase x y):=base_kernel x0 x1 y0 y1
theorem knot (r:∀i:Fin 59,Knot.row i=true)(x y:ℝ)(x0:0≤x)(x1:x≤1)(y0:0≤y)(y1:y≤1):
    Q*T x*T y≤q*binEntropy (adaptiveZero DKnot x y):=by
  have S:=mul_le_mul_of_nonneg_left (Knot.all_row_sound r x0 x1 y0 y1) q_pos.le
  change Q*T x*T y≤q*binEntropy (x*y+fT x*fT y)
  simpa only [Q,mul_assoc] using S
theorem native_DX_factor {x:ℝ}(x0:0≤x)(x1:x≤1)(w0:0≤W x):DX x=ph x*(Q*ph x-d x):=by
  have d:=(d_bounds x0 x1 w0).2.2
  have Qid:Q*ph x^2=q*binEntropy (u x):=by
    rw [ph_sq x0 x1];unfold Q;field_simp
  unfold W at d
  nlinarith only [d,Qid]
theorem arc_miss (x:ℝ):kArc x=x-(adaptiveZero DArc x x):=by
  unfold kArc adaptiveZero DArc
  dsimp
  ring
#print axioms baseline
#print axioms knot
#print axioms native_DX_factor
end FranklRecovery.Native
