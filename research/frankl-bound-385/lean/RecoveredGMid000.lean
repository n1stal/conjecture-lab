import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid000 : chain middleTest (1/16) (35065/131072) [(20223/262144),(12031/131072),(7935/65536),(19709/131072),(5887/32768),(27387/131072),(15613/65536)]=true:=by decide +kernel
#print axioms RecoveredGMid000
end FranklRecovery.Data
