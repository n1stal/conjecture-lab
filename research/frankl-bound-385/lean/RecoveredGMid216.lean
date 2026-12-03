import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid216 : chain middleTest (1006091/1048576) (16132007/16777216) [(8052567/8388608),(16108973/16777216),(4028203/4194304),(16116651/16777216),(8060245/8388608),(16124329/16777216),(2016021/2097152)]=true:=by decide +kernel
#print axioms RecoveredGMid216
end FranklRecovery.Data
