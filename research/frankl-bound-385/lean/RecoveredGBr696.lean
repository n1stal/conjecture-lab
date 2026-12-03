import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGBr696 : chain broadTest (169/1024) (353/2048) [(677/4096),(339/2048),(679/4096),(85/512),(681/4096),(341/2048),(683/4096),(171/1024),(685/4096),(343/2048),(687/4096),(43/256),(689/4096),(345/2048),(691/4096),(173/1024),(693/4096),(347/2048),(87/512),(349/2048),(175/1024),(351/2048),(11/64)]=true:=by decide +kernel
#print axioms RecoveredGBr696
end FranklRecovery.Data
