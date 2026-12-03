import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid280 : chain middleTest (16316279/16777216) (16331635/16777216) [(32636397/33554432),(8160059/8388608),(32644075/33554432),(16323957/16777216),(32651753/33554432),(4081949/4194304),(32659431/33554432)]=true:=by decide +kernel
#print axioms RecoveredGMid280
end FranklRecovery.Data
