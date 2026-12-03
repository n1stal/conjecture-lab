import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags030:Flags:=⟨.up,.up⟩
theorem monoFlagsCheck030:MonoRange.coarseCheck 30 monoFlags030=true:=by decide +kernel
#print axioms monoFlagsCheck030
end FranklRecovery.Features
