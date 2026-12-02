module
public import Statement
public import SourceModel
@[expose] public section
namespace LWWFieldClaim
noncomputable section
set_option linter.unusedSectionVars false
variable {E F W:Type*} [hE:Fintype E] [hDec:DecidableEq E] [hFField:Field F] [hF:Fintype F]
variable [hAdd:AddCommGroup W] [hModule:Module F W] [hFin:Module.Finite F W]

theorem lazzaro_wakefield_weiss_problem_4_3
    (M:Matroid E)(v:E→W)(h:Represents (F:=F) M v)(k:ℕ) :
    matroidChainEvaluation M (Fintype.card F) k=(terminalParityCount (F:=F) v k:ℤ) := by
  change LWWField.matroidChainEvaluation M (Fintype.card F) k =
    (LWWField.terminalParityCount (F:=F) v k:ℤ)
  exact LWWField.lazzaro_wakefield_weiss_problem_4_3 M v h k

#print axioms lazzaro_wakefield_weiss_problem_4_3
end
end LWWFieldClaim
