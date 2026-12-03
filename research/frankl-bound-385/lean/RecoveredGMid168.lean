import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid168 : chain middleTest (983057/1048576) (61681/65536) [(7868295/8388608),(3936067/4194304),(7875973/8388608),(1969953/2097152),(7883651/8388608),(3943745/4194304),(7891329/8388608)]=true:=by decide +kernel
#print axioms RecoveredGMid168
end FranklRecovery.Data
