import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid136 : chain middleTest (929311/1048576) (1908529/2097152) [(466575/524288),(936989/1048576),(235207/262144),(944667/1048576),(474253/524288),(1900851/2097152),(952345/1048576)]=true:=by decide +kernel
#print axioms RecoveredGMid136
end FranklRecovery.Data
