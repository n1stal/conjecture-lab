import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGBr048 : chain broadTest (117/1024) (507/4096) [(235/2048),(59/512),(237/2048),(119/1024),(239/2048),(15/128),(241/2048),(121/1024),(243/2048),(61/512),(245/2048),(123/1024),(247/2048),(31/256),(249/2048),(499/4096),(125/1024),(501/4096),(251/2048),(503/4096),(63/512),(505/4096),(253/2048)]=true:=by decide +kernel
#print axioms RecoveredGBr048
end FranklRecovery.Data
