import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid304 : chain middleTest (16362347/16777216) (16377703/16777216) [(32728533/33554432),(8183093/8388608),(32736211/33554432),(16370025/16777216),(32743889/33554432),(2046733/2097152),(32751567/33554432)]=true:=by decide +kernel
#print axioms RecoveredGMid304
end FranklRecovery.Data
