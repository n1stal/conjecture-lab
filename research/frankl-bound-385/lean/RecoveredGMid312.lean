import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid312 : chain middleTest (16377703/16777216) (16393059/16777216) [(32759245/33554432),(8190771/8388608),(32766923/33554432),(16385381/16777216),(32774601/33554432),(4097305/4194304),(32782279/33554432)]=true:=by decide +kernel
#print axioms RecoveredGMid312
end FranklRecovery.Data
