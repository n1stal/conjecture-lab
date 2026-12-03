import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid272 : chain middleTest (16300923/16777216) (16316279/16777216) [(32605685/33554432),(8152381/8388608),(32613363/33554432),(16308601/16777216),(32621041/33554432),(2039055/2097152),(32628719/33554432)]=true:=by decide +kernel
#print axioms RecoveredGMid272
end FranklRecovery.Data
