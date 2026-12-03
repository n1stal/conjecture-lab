import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid256 : chain middleTest (16254855/16777216) (16285567/16777216) [(8129347/8388608),(16262533/16777216),(4066593/4194304),(16270211/16777216),(8137025/8388608),(16277889/16777216),(127201/131072)]=true:=by decide +kernel
#print axioms RecoveredGMid256
end FranklRecovery.Data
