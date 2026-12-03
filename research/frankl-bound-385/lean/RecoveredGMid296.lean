import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid296 : chain middleTest (16346991/16777216) (16362347/16777216) [(32697821/33554432),(8175415/8388608),(32705499/33554432),(16354669/16777216),(32713177/33554432),(4089627/4194304),(32720855/33554432)]=true:=by decide +kernel
#print axioms RecoveredGMid296
end FranklRecovery.Data
