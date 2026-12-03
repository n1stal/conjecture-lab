import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGKnot24:row 24=true:=by decide +kernel
#print axioms RecoveredGKnot24
end FranklRecovery.Data
