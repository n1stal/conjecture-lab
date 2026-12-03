import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid432 : chain middleTest (16738569/16777216) (33519367/33554432) [(2092801/2097152),(16746247/16777216),(8375043/8388608),(33504011/33554432),(16753925/16777216),(33511689/33554432),(4189441/4194304)]=true:=by decide +kernel
#print axioms RecoveredGMid432
end FranklRecovery.Data
