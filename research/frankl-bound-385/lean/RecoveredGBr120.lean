import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGBr120 : chain broadTest (543/4096) (555/4096) [(1087/8192),(17/128),(1089/8192),(545/4096),(1091/8192),(273/2048),(1093/8192),(547/4096),(1095/8192),(137/1024),(1097/8192),(549/4096),(1099/8192),(275/2048),(1101/8192),(551/4096),(1103/8192),(69/512),(1105/8192),(553/4096),(1107/8192),(277/2048),(1109/8192)]=true:=by decide +kernel
#print axioms RecoveredGBr120
end FranklRecovery.Data
