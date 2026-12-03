import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags169:Flags:=⟨.down,.up⟩
theorem monoFlagsCheck169:MonoRange.coarseCheck 169 monoFlags169=true:=by decide +kernel
#print axioms monoFlagsCheck169
end FranklRecovery.Features
