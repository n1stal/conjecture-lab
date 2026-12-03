import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags147:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck147:MonoRange.coarseCheck 147 monoFlags147=true:=by decide +kernel
#print axioms monoFlagsCheck147
end FranklRecovery.Features
