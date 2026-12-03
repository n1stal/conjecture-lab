import RecoveredIntervalChain
import RecoveredKnotCheck
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredGBr360 : chain broadTest (4749/32768) (4773/32768) [(2375/16384),(4751/32768),(297/2048),(4753/32768),(2377/16384),(4755/32768),(1189/8192),(4757/32768),(2379/16384),(4759/32768),(595/4096),(4761/32768),(2381/16384),(4763/32768),(1191/8192),(4765/32768),(2383/16384),(4767/32768),(149/1024),(4769/32768),(2385/16384),(4771/32768),(1193/8192)]=true:=by decide +kernel
#print axioms RecoveredGBr360
end FranklRecovery.Data
