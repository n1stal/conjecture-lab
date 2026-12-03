import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid264 : chain middleTest (16285567/16777216) (16300923/16777216) [(32574973/33554432),(8144703/8388608),(32582651/33554432),(16293245/16777216),(32590329/33554432),(4074271/4194304),(32598007/33554432)]=true:=by decide +kernel
#print axioms RecoveredGMid264
end FranklRecovery.Data
