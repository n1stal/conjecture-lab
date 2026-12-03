import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags034:Flags:=⟨.up,.up⟩
theorem monoFlagsCheck034:MonoRange.coarseCheck 34 monoFlags034=true:=by decide +kernel
#print axioms monoFlagsCheck034
end FranklRecovery.Features
