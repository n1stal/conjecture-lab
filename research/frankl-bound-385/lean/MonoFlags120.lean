import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags120:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck120:MonoRange.coarseCheck 120 monoFlags120=true:=by decide +kernel
#print axioms monoFlagsCheck120
end FranklRecovery.Features
