import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid096 : chain middleTest (5841303/8388608) (737361/1048576) [(2922571/4194304),(1463205/2097152),(2930249/4194304),(366761/524288),(2937927/4194304),(1470883/2097152),(2945605/4194304)]=true:=by decide +kernel
#print axioms RecoveredGMid096
end FranklRecovery.Data
