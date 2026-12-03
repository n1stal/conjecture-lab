import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid344 : chain middleTest (16439127/16777216) (16454483/16777216) [(32882093/33554432),(8221483/8388608),(32889771/33554432),(16446805/16777216),(32897449/33554432),(4112661/4194304),(32905127/33554432)]=true:=by decide +kernel
#print axioms RecoveredGMid344
end FranklRecovery.Data
