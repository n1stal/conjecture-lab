import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGBr432 : chain broadTest (4821/32768) (4845/32768) [(2411/16384),(4823/32768),(603/4096),(4825/32768),(2413/16384),(4827/32768),(1207/8192),(4829/32768),(2415/16384),(4831/32768),(151/1024),(4833/32768),(2417/16384),(4835/32768),(1209/8192),(4837/32768),(2419/16384),(4839/32768),(605/4096),(4841/32768),(2421/16384),(4843/32768),(1211/8192)]=true:=by decide +kernel
#print axioms RecoveredGBr432
end FranklRecovery.Data
