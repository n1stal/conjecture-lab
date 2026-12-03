import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid144 : chain middleTest (1908529/2097152) (3874643/4194304) [(119523/131072),(1916207/2097152),(960023/1048576),(1923885/2097152),(481931/524288),(1931563/2097152),(967701/1048576)]=true:=by decide +kernel
#print axioms RecoveredGMid144
end FranklRecovery.Data
