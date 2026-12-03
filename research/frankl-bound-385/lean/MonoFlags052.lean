import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags052:Flags:=⟨.up,.unknown⟩
theorem monoFlagsCheck052:MonoRange.coarseCheck 52 monoFlags052=true:=by decide +kernel
#print axioms monoFlagsCheck052
end FranklRecovery.Features
