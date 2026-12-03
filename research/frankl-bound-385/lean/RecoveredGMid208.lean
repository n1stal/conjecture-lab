import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid208 : chain middleTest (250563/262144) (1006091/1048576) [(8021855/8388608),(4012847/4194304),(8029533/8388608),(2008343/2097152),(8037211/8388608),(4020525/4194304),(8044889/8388608)]=true:=by decide +kernel
#print axioms RecoveredGMid208
end FranklRecovery.Data
