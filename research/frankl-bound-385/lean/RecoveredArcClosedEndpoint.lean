import RecoveredSetEndpoint
import RecoveredAllResponses
noncomputable section
namespace FranklRecovery.Final
open Scalar Features Native Verified

/-- Genuine arc kernel is closed. Only the exact scalar plane checks remain. -/
theorem all_arc_pairs : ArcWitness := Verified.arc

theorem family_frequency_gt_385_if_planes {X:Type}[DecidableEq X]
    (F:Finset (Finset X))(hF:F.Nonempty)
    (hc:∀A∈F,∀B∈F,A∪B∈F)(hne:∃A∈F,A.Nonempty)
    (hS:ScalarWitness):
    ∃x:X,(385/1000+eps:ℝ)<(F.filter (fun A=>x∈A)).card/(F.card:ℝ) :=
  SetAdapter.full_union_closed_frequency_gt_385_if_scalar F hF hc hne hS all_arc_pairs

#print axioms family_frequency_gt_385_if_planes
end FranklRecovery.Final
