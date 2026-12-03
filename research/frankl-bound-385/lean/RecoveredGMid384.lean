import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid384 : chain middleTest (16554297/16777216) (16585009/16777216) [(2069767/2097152),(16561975/16777216),(8282907/8388608),(16569653/16777216),(4143373/4194304),(16577331/16777216),(8290585/8388608)]=true:=by decide +kernel
#print axioms RecoveredGMid384
end FranklRecovery.Data
