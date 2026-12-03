import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid400 : chain middleTest (16615721/16777216) (16646433/16777216) [(2077445/2097152),(16623399/16777216),(8313619/8388608),(16631077/16777216),(4158729/4194304),(16638755/16777216),(8321297/8388608)]=true:=by decide +kernel
#print axioms RecoveredGMid400
end FranklRecovery.Data
