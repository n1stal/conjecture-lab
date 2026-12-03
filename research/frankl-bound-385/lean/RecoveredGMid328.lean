import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid328 : chain middleTest (16408415/16777216) (16423771/16777216) [(32820669/33554432),(8206127/8388608),(32828347/33554432),(16416093/16777216),(32836025/33554432),(4104983/4194304),(32843703/33554432)]=true:=by decide +kernel
#print axioms RecoveredGMid328
end FranklRecovery.Data
