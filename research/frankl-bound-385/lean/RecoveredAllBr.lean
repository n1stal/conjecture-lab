import RecoveredGBr000
import RecoveredGBr024
import RecoveredGBr048
import RecoveredGBr072
import RecoveredGBr096
import RecoveredGBr120
import RecoveredGBr144
import RecoveredGBr168
import RecoveredGBr192
import RecoveredGBr216
import RecoveredGBr240
import RecoveredGBr264
import RecoveredGBr288
import RecoveredGBr312
import RecoveredGBr336
import RecoveredGBr360
import RecoveredGBr384
import RecoveredGBr408
import RecoveredGBr432
import RecoveredGBr456
import RecoveredGBr480
import RecoveredGBr504
import RecoveredGBr528
import RecoveredGBr552
import RecoveredGBr576
import RecoveredGBr600
import RecoveredGBr624
import RecoveredGBr648
import RecoveredGBr672
import RecoveredGBr696
import RecoveredGBr720
import RecoveredGBr744
import RecoveredGBr768
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredAllBr :∀x:ℝ,((0):ℝ)≤x→x≤((1):ℝ)→binEntropy x≤4/5*ph x+27/400:=by
  simpa only [Rat.cast_div,Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat] using (interval_join (interval_join (interval_join (interval_join (interval_join (chain_lift (fun h0 h1 hx hg=>broadTest_sound h0 h1 hx hg) (0) (3/32) _ RecoveredGBr000) (chain_lift (fun h0 h1 hx hg=>broadTest_sound h0 h1 hx hg) (3/32) (117/1024) _ RecoveredGBr024)) (interval_join (chain_lift (fun h0 h1 hx hg=>broadTest_sound h0 h1 hx hg) (117/1024) (507/4096) _ RecoveredGBr048) (chain_lift (fun h0 h1 hx hg=>broadTest_sound h0 h1 hx hg) (507/4096) (531/4096) _ RecoveredGBr072))) (interval_join (interval_join (chain_lift (fun h0 h1 hx hg=>broadTest_sound h0 h1 hx hg) (531/4096) (543/4096) _ RecoveredGBr096) (chain_lift (fun h0 h1 hx hg=>broadTest_sound h0 h1 hx hg) (543/4096) (555/4096) _ RecoveredGBr120)) (interval_join (chain_lift (fun h0 h1 hx hg=>broadTest_sound h0 h1 hx hg) (555/4096) (1123/8192) _ RecoveredGBr144) (chain_lift (fun h0 h1 hx hg=>broadTest_sound h0 h1 hx hg) (1123/8192) (1135/8192) _ RecoveredGBr168)))) (interval_join (interval_join (interval_join (chain_lift (fun h0 h1 hx hg=>broadTest_sound h0 h1 hx hg) (1135/8192) (1147/8192) _ RecoveredGBr192) (chain_lift (fun h0 h1 hx hg=>broadTest_sound h0 h1 hx hg) (1147/8192) (4629/32768) _ RecoveredGBr216)) (interval_join (chain_lift (fun h0 h1 hx hg=>broadTest_sound h0 h1 hx hg) (4629/32768) (4653/32768) _ RecoveredGBr240) (chain_lift (fun h0 h1 hx hg=>broadTest_sound h0 h1 hx hg) (4653/32768) (4677/32768) _ RecoveredGBr264))) (interval_join (interval_join (chain_lift (fun h0 h1 hx hg=>broadTest_sound h0 h1 hx hg) (4677/32768) (4701/32768) _ RecoveredGBr288) (chain_lift (fun h0 h1 hx hg=>broadTest_sound h0 h1 hx hg) (4701/32768) (4725/32768) _ RecoveredGBr312)) (interval_join (chain_lift (fun h0 h1 hx hg=>broadTest_sound h0 h1 hx hg) (4725/32768) (4749/32768) _ RecoveredGBr336) (chain_lift (fun h0 h1 hx hg=>broadTest_sound h0 h1 hx hg) (4749/32768) (4773/32768) _ RecoveredGBr360))))) (interval_join (interval_join (interval_join (interval_join (chain_lift (fun h0 h1 hx hg=>broadTest_sound h0 h1 hx hg) (4773/32768) (4797/32768) _ RecoveredGBr384) (chain_lift (fun h0 h1 hx hg=>broadTest_sound h0 h1 hx hg) (4797/32768) (4821/32768) _ RecoveredGBr408)) (interval_join (chain_lift (fun h0 h1 hx hg=>broadTest_sound h0 h1 hx hg) (4821/32768) (4845/32768) _ RecoveredGBr432) (chain_lift (fun h0 h1 hx hg=>broadTest_sound h0 h1 hx hg) (4845/32768) (4869/32768) _ RecoveredGBr456))) (interval_join (interval_join (chain_lift (fun h0 h1 hx hg=>broadTest_sound h0 h1 hx hg) (4869/32768) (4893/32768) _ RecoveredGBr480) (chain_lift (fun h0 h1 hx hg=>broadTest_sound h0 h1 hx hg) (4893/32768) (4917/32768) _ RecoveredGBr504)) (interval_join (chain_lift (fun h0 h1 hx hg=>broadTest_sound h0 h1 hx hg) (4917/32768) (309/2048) _ RecoveredGBr528) (chain_lift (fun h0 h1 hx hg=>broadTest_sound h0 h1 hx hg) (309/2048) (39/256) _ RecoveredGBr552)))) (interval_join (interval_join (interval_join (chain_lift (fun h0 h1 hx hg=>broadTest_sound h0 h1 hx hg) (39/256) (315/2048) _ RecoveredGBr576) (chain_lift (fun h0 h1 hx hg=>broadTest_sound h0 h1 hx hg) (315/2048) (159/1024) _ RecoveredGBr600)) (interval_join (chain_lift (fun h0 h1 hx hg=>broadTest_sound h0 h1 hx hg) (159/1024) (1291/8192) _ RecoveredGBr624) (chain_lift (fun h0 h1 hx hg=>broadTest_sound h0 h1 hx hg) (1291/8192) (1315/8192) _ RecoveredGBr648))) (interval_join (interval_join (chain_lift (fun h0 h1 hx hg=>broadTest_sound h0 h1 hx hg) (1315/8192) (169/1024) _ RecoveredGBr672) (chain_lift (fun h0 h1 hx hg=>broadTest_sound h0 h1 hx hg) (169/1024) (353/2048) _ RecoveredGBr696)) (interval_join (chain_lift (fun h0 h1 hx hg=>broadTest_sound h0 h1 hx hg) (353/2048) (193/1024) _ RecoveredGBr720) (interval_join (chain_lift (fun h0 h1 hx hg=>broadTest_sound h0 h1 hx hg) (193/1024) (17/64) _ RecoveredGBr744) (chain_lift (fun h0 h1 hx hg=>broadTest_sound h0 h1 hx hg) (17/64) (1) _ RecoveredGBr768)))))))
#print axioms RecoveredAllBr
end FranklRecovery.Data
