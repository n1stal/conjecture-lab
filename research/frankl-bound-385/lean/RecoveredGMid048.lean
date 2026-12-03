import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid048 : chain middleTest (351405/524288) (2861147/4194304) [(1409459/2097152),(706649/1048576),(1417137/2097152),(88811/131072),(1424815/2097152),(2853469/4194304),(714327/1048576)]=true:=by decide +kernel
#print axioms RecoveredGMid048
end FranklRecovery.Data
