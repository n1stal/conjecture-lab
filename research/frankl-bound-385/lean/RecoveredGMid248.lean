import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid248 : chain middleTest (16224143/16777216) (16254855/16777216) [(8113991/8388608),(16231821/16777216),(4058915/4194304),(16239499/16777216),(8121669/8388608),(16247177/16777216),(2031377/2097152)]=true:=by decide +kernel
#print axioms RecoveredGMid248
end FranklRecovery.Data
