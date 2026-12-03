import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid224 : chain middleTest (16132007/16777216) (16162719/16777216) [(8067923/8388608),(16139685/16777216),(4035881/4194304),(16147363/16777216),(8075601/8388608),(16155041/16777216),(504965/524288)]=true:=by decide +kernel
#print axioms RecoveredGMid224
end FranklRecovery.Data
