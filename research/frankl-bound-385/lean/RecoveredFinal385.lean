import RecoveredArcClosedEndpoint
import RecoveredAllPackedPieces
noncomputable section
namespace FranklRecovery.Final
open Scalar Features Native Verified

theorem all_scalar_planes : ScalarWitness :=
  actual_scalar_certificate_packed nonnegative_W

/-- Every nontrivial finite union-closed family of finite sets over an arbitrary
ground type has an element of frequency strictly greater than 0.385000001.
This is an improved lower bound, not a proof of the half-frequency conjecture. -/
theorem union_closed_frequency_gt_385 {X:Type}[DecidableEq X]
    (F:Finset (Finset X))(hF:F.Nonempty)
    (hc:∀A∈F,∀B∈F,A∪B∈F)(hne:∃A∈F,A.Nonempty):
    ∃x:X,(385/1000+eps:ℝ)<(F.filter (fun A=>x∈A)).card/(F.card:ℝ) :=
  family_frequency_gt_385_if_planes F hF hc hne all_scalar_planes

#print axioms union_closed_frequency_gt_385
end FranklRecovery.Final
