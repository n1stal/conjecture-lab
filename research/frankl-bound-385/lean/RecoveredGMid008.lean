import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid008 : chain middleTest (35065/131072) (120037/262144) [(4863/16384),(42743/131072),(23291/65536),(50421/131072),(13565/32768),(112359/262144),(58099/131072)]=true:=by decide +kernel
#print axioms RecoveredGMid008
end FranklRecovery.Data
