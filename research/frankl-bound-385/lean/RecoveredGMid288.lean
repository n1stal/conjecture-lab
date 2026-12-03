import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid288 : chain middleTest (16331635/16777216) (16346991/16777216) [(32667109/33554432),(8167737/8388608),(32674787/33554432),(16339313/16777216),(32682465/33554432),(1021447/1048576),(32690143/33554432)]=true:=by decide +kernel
#print axioms RecoveredGMid288
end FranklRecovery.Data
