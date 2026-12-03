import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid184 : chain middleTest (990735/1048576) (497287/524288) [(7929719/8388608),(3966779/4194304),(7937397/8388608),(1985309/2097152),(7945075/8388608),(3974457/4194304),(7952753/8388608)]=true:=by decide +kernel
#print axioms RecoveredGMid184
end FranklRecovery.Data
