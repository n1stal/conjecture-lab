import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid424 : chain middleTest (16707857/16777216) (16738569/16777216) [(1044481/1048576),(16715535/16777216),(8359687/8388608),(16723213/16777216),(4181763/4194304),(16730891/16777216),(8367365/8388608)]=true:=by decide +kernel
#print axioms RecoveredGMid424
end FranklRecovery.Data
