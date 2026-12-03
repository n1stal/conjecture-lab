import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGBr528 : chain broadTest (4917/32768) (309/2048) [(2459/16384),(4919/32768),(615/4096),(4921/32768),(2461/16384),(4923/32768),(1231/8192),(4925/32768),(2463/16384),(4927/32768),(77/512),(4929/32768),(2465/16384),(4931/32768),(1233/8192),(4933/32768),(2467/16384),(4935/32768),(617/4096),(4937/32768),(2469/16384),(1235/8192),(2471/16384)]=true:=by decide +kernel
#print axioms RecoveredGBr528
end FranklRecovery.Data
