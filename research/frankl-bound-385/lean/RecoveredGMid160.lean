import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid160 : chain middleTest (3905355/4194304) (983057/1048576) [(1954597/2097152),(3913033/4194304),(489609/524288),(3920711/4194304),(1962275/2097152),(3928389/4194304),(7860617/8388608)]=true:=by decide +kernel
#print axioms RecoveredGMid160
end FranklRecovery.Data
