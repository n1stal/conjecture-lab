import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGBr648 : chain broadTest (1291/8192) (1315/8192) [(323/2048),(1293/8192),(647/4096),(1295/8192),(81/512),(1297/8192),(649/4096),(1299/8192),(325/2048),(1301/8192),(651/4096),(1303/8192),(163/1024),(1305/8192),(653/4096),(1307/8192),(327/2048),(1309/8192),(655/4096),(1311/8192),(41/256),(1313/8192),(657/4096)]=true:=by decide +kernel
#print axioms RecoveredGBr648
end FranklRecovery.Data
