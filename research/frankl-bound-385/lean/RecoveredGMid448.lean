import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid448 : chain middleTest (67088641/67108864) (4095/4096) []=true:=by decide +kernel
#print axioms RecoveredGMid448
end FranklRecovery.Data
