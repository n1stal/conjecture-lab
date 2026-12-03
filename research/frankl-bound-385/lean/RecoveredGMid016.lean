import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid016 : chain middleTest (120037/262144) (73455/131072) [(30969/65536),(127715/262144),(65777/131072),(135393/262144),(4351/8192),(143071/262144),(289981/524288)]=true:=by decide +kernel
#print axioms RecoveredGMid016
end FranklRecovery.Data
