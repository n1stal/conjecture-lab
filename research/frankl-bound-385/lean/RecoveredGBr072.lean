import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGBr072 : chain broadTest (507/4096) (531/4096) [(127/1024),(509/4096),(255/2048),(511/4096),(1/8),(513/4096),(257/2048),(515/4096),(129/1024),(517/4096),(259/2048),(519/4096),(65/512),(521/4096),(261/2048),(523/4096),(131/1024),(525/4096),(263/2048),(527/4096),(33/256),(529/4096),(265/2048)]=true:=by decide +kernel
#print axioms RecoveredGBr072
end FranklRecovery.Data
