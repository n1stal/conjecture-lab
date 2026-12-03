import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid040 : chain middleTest (675937/1048576) (351405/524288) [(21243/32768),(683615/1048576),(343727/524288),(691293/1048576),(173783/262144),(698971/1048576),(1401781/2097152)]=true:=by decide +kernel
#print axioms RecoveredGMid040
end FranklRecovery.Data
