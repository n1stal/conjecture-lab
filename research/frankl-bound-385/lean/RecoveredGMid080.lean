import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid080 : chain middleTest (2899537/4194304) (2907215/4194304) [(11601987/16777216),(5802913/8388608),(11609665/16777216),(181461/262144),(11617343/16777216),(5810591/8388608),(11625021/16777216)]=true:=by decide +kernel
#print axioms RecoveredGMid080
end FranklRecovery.Data
