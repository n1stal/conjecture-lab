import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid376 : chain middleTest (16523585/16777216) (16554297/16777216) [(258241/262144),(16531263/16777216),(8267551/8388608),(16538941/16777216),(4135695/4194304),(16546619/16777216),(8275229/8388608)]=true:=by decide +kernel
#print axioms RecoveredGMid376
end FranklRecovery.Data
