import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid024 : chain middleTest (73455/131072) (645225/1048576) [(297659/524288),(150749/262144),(305337/524288),(38647/65536),(313015/524288),(158427/262144),(320693/524288)]=true:=by decide +kernel
#print axioms RecoveredGMid024
end FranklRecovery.Data
