import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid392 : chain middleTest (16585009/16777216) (16615721/16777216) [(1036803/1048576),(16592687/16777216),(8298263/8388608),(16600365/16777216),(4151051/4194304),(16608043/16777216),(8305941/8388608)]=true:=by decide +kernel
#print axioms RecoveredGMid392
end FranklRecovery.Data
