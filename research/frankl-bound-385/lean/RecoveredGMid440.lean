import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid440 : chain middleTest (33519367/33554432) (67088641/67108864) [(16761603/16777216),(33527045/33554432),(8382721/8388608),(33534723/33554432),(16769281/16777216),(67080963/67108864),(33542401/33554432)]=true:=by decide +kernel
#print axioms RecoveredGMid440
end FranklRecovery.Data
