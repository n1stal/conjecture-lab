import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags165:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck165:MonoRange.coarseCheck 165 monoFlags165=true:=by decide +kernel
#print axioms monoFlagsCheck165
end FranklRecovery.Features
