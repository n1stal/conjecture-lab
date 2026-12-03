import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGKnot04:row 4=true:=by decide +kernel
#print axioms RecoveredGKnot04
end FranklRecovery.Data
