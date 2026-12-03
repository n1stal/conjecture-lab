import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid360 : chain middleTest (16469839/16777216) (16492873/16777216) [(32943517/33554432),(8236839/8388608),(32951195/33554432),(16477517/16777216),(4120339/4194304),(16485195/16777216),(8244517/8388608)]=true:=by decide +kernel
#print axioms RecoveredGMid360
end FranklRecovery.Data
