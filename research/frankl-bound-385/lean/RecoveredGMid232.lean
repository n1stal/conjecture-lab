import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid232 : chain middleTest (16162719/16777216) (16193431/16777216) [(8083279/8388608),(16170397/16777216),(4043559/4194304),(16178075/16777216),(8090957/8388608),(16185753/16777216),(2023699/2097152)]=true:=by decide +kernel
#print axioms RecoveredGMid232
end FranklRecovery.Data
