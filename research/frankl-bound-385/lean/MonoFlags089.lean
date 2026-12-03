import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags089:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck089:MonoRange.coarseCheck 89 monoFlags089=true:=by decide +kernel
#print axioms monoFlagsCheck089
end FranklRecovery.Features
