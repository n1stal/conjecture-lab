import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid120 : chain middleTest (196817/262144) (212173/262144) [(397473/524288),(12541/16384),(405151/524288),(204495/262144),(412829/524288),(104167/131072),(420507/524288)]=true:=by decide +kernel
#print axioms RecoveredGMid120
end FranklRecovery.Data
