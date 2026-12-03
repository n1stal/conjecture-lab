import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid200 : chain middleTest (998413/1048576) (250563/262144) [(7991143/8388608),(3997491/4194304),(7998821/8388608),(2000665/2097152),(8006499/8388608),(4005169/4194304),(8014177/8388608)]=true:=by decide +kernel
#print axioms RecoveredGMid200
end FranklRecovery.Data
