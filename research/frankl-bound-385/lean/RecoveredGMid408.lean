import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid408 : chain middleTest (16646433/16777216) (16677145/16777216) [(520321/524288),(16654111/16777216),(8328975/8388608),(16661789/16777216),(4166407/4194304),(16669467/16777216),(8336653/8388608)]=true:=by decide +kernel
#print axioms RecoveredGMid408
end FranklRecovery.Data
