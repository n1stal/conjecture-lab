import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid240 : chain middleTest (16193431/16777216) (16224143/16777216) [(8098635/8388608),(16201109/16777216),(4051237/4194304),(16208787/16777216),(8106313/8388608),(16216465/16777216),(1013769/1048576)]=true:=by decide +kernel
#print axioms RecoveredGMid240
end FranklRecovery.Data
