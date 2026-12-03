import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid416 : chain middleTest (16677145/16777216) (16707857/16777216) [(2085123/2097152),(16684823/16777216),(8344331/8388608),(16692501/16777216),(4174085/4194304),(16700179/16777216),(8352009/8388608)]=true:=by decide +kernel
#print axioms RecoveredGMid416
end FranklRecovery.Data
