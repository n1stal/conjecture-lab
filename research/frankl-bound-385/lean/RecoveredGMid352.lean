import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid352 : chain middleTest (16454483/16777216) (16469839/16777216) [(32912805/33554432),(8229161/8388608),(32920483/33554432),(16462161/16777216),(32928161/33554432),(1029125/1048576),(32935839/33554432)]=true:=by decide +kernel
#print axioms RecoveredGMid352
end FranklRecovery.Data
