import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid088 : chain middleTest (2907215/4194304) (5841303/8388608) [(11632699/16777216),(5818269/8388608),(1455527/2097152),(5825947/8388608),(2914893/4194304),(5833625/8388608),(729683/1048576)]=true:=by decide +kernel
#print axioms RecoveredGMid088
end FranklRecovery.Data
