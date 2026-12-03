import RecoveredAllMid
import RecoveredActualTailPayment
open Real FranklEntropy
open scoped BigOperators
noncomputable section
namespace FranklRecovery.Verified
open Scalar Features
theorem gate (x:ℝ)(h0:0≤x)(h1:x≤1):Gate x:=by
  by_cases hl:x≤1/16
  · exact gate_left h0 hl
  by_cases hr:4095/4096≤x
  · exact gate_right hr h1
  exact Data.RecoveredAllMid x (le_of_not_ge hl) (le_of_not_ge hr)
theorem nonnegative_W (x:ℝ)(h0:0≤x)(h1:x≤1):0≤W x:=(gate x h0 h1).1
theorem income {Ω U V:Type}[Fintype Ω][Fintype U][Fintype V]
    (P:Law Ω)(x:Ω→Bool)(u:Ω→U)(d:Ω→V)(e:U→V)(he:d=e∘u)
    (low:posteriorMoment P x u binEntropy≤z0):
    let F:=actualProfile (push P u) (localProb P x u)
    NativeTail.incomeCoeff ((push P x).mass false)*F.defect≤NativeTail.Atrace P x u d+mu*Q*F.p^2:=
  NativeTail.actual_tail_pay P x u d e he low (fun a=>gate _ (localProb_bounds P x u a).1 (localProb_bounds P x u a).2)
#print axioms gate
#print axioms income
end FranklRecovery.Verified
