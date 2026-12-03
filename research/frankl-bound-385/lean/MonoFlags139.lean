import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags139:Flags:=⟨.unknown,.unknown⟩
theorem monoFlagsCheck139:MonoRange.coarseCheck 139 monoFlags139=true:=by decide +kernel
#print axioms monoFlagsCheck139
end FranklRecovery.Features
