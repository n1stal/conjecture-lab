import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid152 : chain middleTest (3874643/4194304) (3905355/4194304) [(1939241/2097152),(3882321/4194304),(242885/262144),(3889999/4194304),(1946919/2097152),(3897677/4194304),(975379/1048576)]=true:=by decide +kernel
#print axioms RecoveredGMid152
end FranklRecovery.Data
