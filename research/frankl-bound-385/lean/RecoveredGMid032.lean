import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid032 : chain middleTest (645225/1048576) (675937/1048576) [(81133/131072),(652903/1048576),(328371/524288),(660581/1048576),(166105/262144),(668259/1048576),(336049/524288)]=true:=by decide +kernel
#print axioms RecoveredGMid032
end FranklRecovery.Data
