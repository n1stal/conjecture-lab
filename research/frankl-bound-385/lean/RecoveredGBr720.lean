import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGBr720 : chain broadTest (353/2048) (193/1024) [(177/1024),(355/2048),(89/512),(357/2048),(179/1024),(359/2048),(45/256),(361/2048),(181/1024),(363/2048),(91/512),(365/2048),(183/1024),(367/2048),(23/128),(185/1024),(93/512),(187/1024),(47/256),(189/1024),(95/512),(191/1024),(3/16)]=true:=by decide +kernel
#print axioms RecoveredGBr720
end FranklRecovery.Data
