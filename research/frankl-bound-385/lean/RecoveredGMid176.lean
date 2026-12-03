import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid176 : chain middleTest (61681/65536) (990735/1048576) [(7899007/8388608),(3951423/4194304),(7906685/8388608),(1977631/2097152),(7914363/8388608),(3959101/4194304),(7922041/8388608)]=true:=by decide +kernel
#print axioms RecoveredGMid176
end FranklRecovery.Data
