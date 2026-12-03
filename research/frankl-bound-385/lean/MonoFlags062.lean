import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags062:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck062:MonoRange.coarseCheck 62 monoFlags062=true:=by decide +kernel
#print axioms monoFlagsCheck062
end FranklRecovery.Features
