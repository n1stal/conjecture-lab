import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGBr096 : chain broadTest (531/4096) (543/4096) [(1063/8192),(133/1024),(1065/8192),(533/4096),(1067/8192),(267/2048),(1069/8192),(535/4096),(1071/8192),(67/512),(1073/8192),(537/4096),(1075/8192),(269/2048),(1077/8192),(539/4096),(1079/8192),(135/1024),(1081/8192),(541/4096),(1083/8192),(271/2048),(1085/8192)]=true:=by decide +kernel
#print axioms RecoveredGBr096
end FranklRecovery.Data
