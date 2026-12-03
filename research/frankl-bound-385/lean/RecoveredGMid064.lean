import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid064 : chain middleTest (5764523/8388608) (2891859/4194304) [(2884181/4194304),(5772201/8388608),(11548241/16777216),(722005/1048576),(11555919/16777216),(5779879/8388608),(11563597/16777216)]=true:=by decide +kernel
#print axioms RecoveredGMid064
end FranklRecovery.Data
