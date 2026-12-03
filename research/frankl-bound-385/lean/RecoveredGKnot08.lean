import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGKnot08:row 8=true:=by decide +kernel
#print axioms RecoveredGKnot08
end FranklRecovery.Data
