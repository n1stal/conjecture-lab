import RecoveredGMid000
import RecoveredGMid008
import RecoveredGMid016
import RecoveredGMid024
import RecoveredGMid032
import RecoveredGMid040
import RecoveredGMid048
import RecoveredGMid056
import RecoveredGMid064
import RecoveredGMid072
import RecoveredGMid080
import RecoveredGMid088
import RecoveredGMid096
import RecoveredGMid104
import RecoveredGMid112
import RecoveredGMid120
import RecoveredGMid128
import RecoveredGMid136
import RecoveredGMid144
import RecoveredGMid152
import RecoveredGMid160
import RecoveredGMid168
import RecoveredGMid176
import RecoveredGMid184
import RecoveredGMid192
import RecoveredGMid200
import RecoveredGMid208
import RecoveredGMid216
import RecoveredGMid224
import RecoveredGMid232
import RecoveredGMid240
import RecoveredGMid248
import RecoveredGMid256
import RecoveredGMid264
import RecoveredGMid272
import RecoveredGMid280
import RecoveredGMid288
import RecoveredGMid296
import RecoveredGMid304
import RecoveredGMid312
import RecoveredGMid320
import RecoveredGMid328
import RecoveredGMid336
import RecoveredGMid344
import RecoveredGMid352
import RecoveredGMid360
import RecoveredGMid368
import RecoveredGMid376
import RecoveredGMid384
import RecoveredGMid392
import RecoveredGMid400
import RecoveredGMid408
import RecoveredGMid416
import RecoveredGMid424
import RecoveredGMid432
import RecoveredGMid440
import RecoveredGMid448
open FranklRecovery.IBox FranklRecovery.Knot FranklRecovery.Scalar FranklMaxCert Real
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
namespace FranklRecovery.Data
theorem RecoveredAllMid :∀x:ℝ,((1/16):ℝ)≤x→x≤((4095/4096):ℝ)→Gate x:=by
  simpa only [Rat.cast_div,Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat] using (interval_join (interval_join (interval_join (interval_join (interval_join (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (1/16) (35065/131072) _ RecoveredGMid000) (interval_join (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (35065/131072) (120037/262144) _ RecoveredGMid008) (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (120037/262144) (73455/131072) _ RecoveredGMid016))) (interval_join (interval_join (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (73455/131072) (645225/1048576) _ RecoveredGMid024) (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (645225/1048576) (675937/1048576) _ RecoveredGMid032)) (interval_join (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (675937/1048576) (351405/524288) _ RecoveredGMid040) (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (351405/524288) (2861147/4194304) _ RecoveredGMid048)))) (interval_join (interval_join (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (2861147/4194304) (5764523/8388608) _ RecoveredGMid056) (interval_join (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (5764523/8388608) (2891859/4194304) _ RecoveredGMid064) (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (2891859/4194304) (2899537/4194304) _ RecoveredGMid072))) (interval_join (interval_join (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (2899537/4194304) (2907215/4194304) _ RecoveredGMid080) (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (2907215/4194304) (5841303/8388608) _ RecoveredGMid088)) (interval_join (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (5841303/8388608) (737361/1048576) _ RecoveredGMid096) (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (737361/1048576) (752717/1048576) _ RecoveredGMid104))))) (interval_join (interval_join (interval_join (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (752717/1048576) (196817/262144) _ RecoveredGMid112) (interval_join (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (196817/262144) (212173/262144) _ RecoveredGMid120) (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (212173/262144) (929311/1048576) _ RecoveredGMid128))) (interval_join (interval_join (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (929311/1048576) (1908529/2097152) _ RecoveredGMid136) (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (1908529/2097152) (3874643/4194304) _ RecoveredGMid144)) (interval_join (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (3874643/4194304) (3905355/4194304) _ RecoveredGMid152) (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (3905355/4194304) (983057/1048576) _ RecoveredGMid160)))) (interval_join (interval_join (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (983057/1048576) (61681/65536) _ RecoveredGMid168) (interval_join (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (61681/65536) (990735/1048576) _ RecoveredGMid176) (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (990735/1048576) (497287/524288) _ RecoveredGMid184))) (interval_join (interval_join (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (497287/524288) (998413/1048576) _ RecoveredGMid192) (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (998413/1048576) (250563/262144) _ RecoveredGMid200)) (interval_join (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (250563/262144) (1006091/1048576) _ RecoveredGMid208) (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (1006091/1048576) (16132007/16777216) _ RecoveredGMid216)))))) (interval_join (interval_join (interval_join (interval_join (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (16132007/16777216) (16162719/16777216) _ RecoveredGMid224) (interval_join (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (16162719/16777216) (16193431/16777216) _ RecoveredGMid232) (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (16193431/16777216) (16224143/16777216) _ RecoveredGMid240))) (interval_join (interval_join (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (16224143/16777216) (16254855/16777216) _ RecoveredGMid248) (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (16254855/16777216) (16285567/16777216) _ RecoveredGMid256)) (interval_join (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (16285567/16777216) (16300923/16777216) _ RecoveredGMid264) (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (16300923/16777216) (16316279/16777216) _ RecoveredGMid272)))) (interval_join (interval_join (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (16316279/16777216) (16331635/16777216) _ RecoveredGMid280) (interval_join (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (16331635/16777216) (16346991/16777216) _ RecoveredGMid288) (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (16346991/16777216) (16362347/16777216) _ RecoveredGMid296))) (interval_join (interval_join (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (16362347/16777216) (16377703/16777216) _ RecoveredGMid304) (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (16377703/16777216) (16393059/16777216) _ RecoveredGMid312)) (interval_join (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (16393059/16777216) (16408415/16777216) _ RecoveredGMid320) (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (16408415/16777216) (16423771/16777216) _ RecoveredGMid328))))) (interval_join (interval_join (interval_join (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (16423771/16777216) (16439127/16777216) _ RecoveredGMid336) (interval_join (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (16439127/16777216) (16454483/16777216) _ RecoveredGMid344) (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (16454483/16777216) (16469839/16777216) _ RecoveredGMid352))) (interval_join (interval_join (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (16469839/16777216) (16492873/16777216) _ RecoveredGMid360) (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (16492873/16777216) (16523585/16777216) _ RecoveredGMid368)) (interval_join (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (16523585/16777216) (16554297/16777216) _ RecoveredGMid376) (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (16554297/16777216) (16585009/16777216) _ RecoveredGMid384)))) (interval_join (interval_join (interval_join (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (16585009/16777216) (16615721/16777216) _ RecoveredGMid392) (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (16615721/16777216) (16646433/16777216) _ RecoveredGMid400)) (interval_join (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (16646433/16777216) (16677145/16777216) _ RecoveredGMid408) (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (16677145/16777216) (16707857/16777216) _ RecoveredGMid416))) (interval_join (interval_join (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (16707857/16777216) (16738569/16777216) _ RecoveredGMid424) (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (16738569/16777216) (33519367/33554432) _ RecoveredGMid432)) (interval_join (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (33519367/33554432) (67088641/67108864) _ RecoveredGMid440) (chain_lift (fun h0 h1 hx hg=>middleTest_sound h0 h1 hx hg) (67088641/67108864) (4095/4096) _ RecoveredGMid448)))))))
#print axioms RecoveredAllMid
end FranklRecovery.Data
