import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGBr408 : chain broadTest (4797/32768) (4821/32768) [(2399/16384),(4799/32768),(75/512),(4801/32768),(2401/16384),(4803/32768),(1201/8192),(4805/32768),(2403/16384),(4807/32768),(601/4096),(4809/32768),(2405/16384),(4811/32768),(1203/8192),(4813/32768),(2407/16384),(4815/32768),(301/2048),(4817/32768),(2409/16384),(4819/32768),(1205/8192)]=true:=by decide +kernel
#print axioms RecoveredGBr408
end FranklRecovery.Data
