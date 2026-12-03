import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid368 : chain middleTest (16492873/16777216) (16523585/16777216) [(2062089/2097152),(16500551/16777216),(8252195/8388608),(16508229/16777216),(4128017/4194304),(16515907/16777216),(8259873/8388608)]=true:=by decide +kernel
#print axioms RecoveredGMid368
end FranklRecovery.Data
