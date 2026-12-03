import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGBr744 : chain broadTest (193/1024) (17/64) [(97/512),(195/1024),(49/256),(197/1024),(99/512),(25/128),(101/512),(51/256),(103/512),(13/64),(105/512),(53/256),(107/512),(27/128),(55/256),(7/32),(57/256),(29/128),(59/256),(15/64),(31/128),(1/4),(33/128)]=true:=by decide +kernel
#print axioms RecoveredGBr744
end FranklRecovery.Data
