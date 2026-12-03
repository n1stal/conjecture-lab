import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid320 : chain middleTest (16393059/16777216) (16408415/16777216) [(32789957/33554432),(8198449/8388608),(32797635/33554432),(16400737/16777216),(32805313/33554432),(512643/524288),(32812991/33554432)]=true:=by decide +kernel
#print axioms RecoveredGMid320
end FranklRecovery.Data
