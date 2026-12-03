import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid336 : chain middleTest (16423771/16777216) (16439127/16777216) [(32851381/33554432),(8213805/8388608),(32859059/33554432),(16431449/16777216),(32866737/33554432),(2054411/2097152),(32874415/33554432)]=true:=by decide +kernel
#print axioms RecoveredGMid336
end FranklRecovery.Data
