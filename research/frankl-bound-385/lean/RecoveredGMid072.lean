import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid072 : chain middleTest (2891859/4194304) (2899537/4194304) [(11571275/16777216),(5787557/8388608),(11578953/16777216),(1447849/2097152),(11586631/16777216),(5795235/8388608),(11594309/16777216)]=true:=by decide +kernel
#print axioms RecoveredGMid072
end FranklRecovery.Data
