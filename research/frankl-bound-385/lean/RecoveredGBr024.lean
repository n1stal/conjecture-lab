import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGBr024 : chain broadTest (3/32) (117/1024) [(49/512),(99/1024),(25/256),(101/1024),(51/512),(103/1024),(13/128),(105/1024),(53/512),(107/1024),(27/256),(109/1024),(55/512),(111/1024),(7/64),(113/1024),(227/2048),(57/512),(229/2048),(115/1024),(231/2048),(29/256),(233/2048)]=true:=by decide +kernel
#print axioms RecoveredGBr024
end FranklRecovery.Data
