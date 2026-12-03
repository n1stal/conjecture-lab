import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGBr672 : chain broadTest (1315/8192) (169/1024) [(329/2048),(1317/8192),(659/4096),(1319/8192),(165/1024),(1321/8192),(661/4096),(1323/8192),(331/2048),(1325/8192),(663/4096),(83/512),(665/4096),(333/2048),(667/4096),(167/1024),(669/4096),(335/2048),(671/4096),(21/128),(673/4096),(337/2048),(675/4096)]=true:=by decide +kernel
#print axioms RecoveredGBr672
end FranklRecovery.Data
