import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGMid192 : chain middleTest (497287/524288) (998413/1048576) [(7960431/8388608),(3982135/4194304),(7968109/8388608),(1992987/2097152),(7975787/8388608),(3989813/4194304),(7983465/8388608)]=true:=by decide +kernel
#print axioms RecoveredGMid192
end FranklRecovery.Data
