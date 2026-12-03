import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid112 : chain middleTest (752717/1048576) (196817/262144) [(189139/262144),(760395/1048576),(382117/524288),(768073/1048576),(96489/131072),(775751/1048576),(389795/524288)]=true:=by decide +kernel
#print axioms RecoveredGMid112
end FranklRecovery.Data
