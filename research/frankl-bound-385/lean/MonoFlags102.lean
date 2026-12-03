import RecoveredMonotoneRowGate
namespace FranklRecovery.Features
open FranklRecovery.MonoRange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def monoFlags102:Flags:=⟨.up,.down⟩
theorem monoFlagsCheck102:MonoRange.coarseCheck 102 monoFlags102=true:=by decide +kernel
#print axioms monoFlagsCheck102
end FranklRecovery.Features
