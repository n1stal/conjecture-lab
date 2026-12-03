import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid056 : chain middleTest (2861147/4194304) (5764523/8388608) [(1432493/2097152),(2868825/4194304),(359083/524288),(5749167/8388608),(2876503/4194304),(5756845/8388608),(1440171/2097152)]=true:=by decide +kernel
#print axioms RecoveredGMid056
end FranklRecovery.Data
