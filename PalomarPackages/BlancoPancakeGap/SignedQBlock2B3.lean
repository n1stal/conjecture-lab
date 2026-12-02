module

public import SignedOrbitVal2

@[expose] public section

-- These options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
namespace Pancake
open scoped BigOperators Matrix ComplexOrder
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def blockD2B3:ℤ := 455834448000196636593033073688735401073585103103619731007323708039392783535588555240800
def blockW2B3:Array ℤ := #[75972408000032772765505512281455900178930850517269955167887284673232130589264759206800,75972408000032772765505512281455900178930850517269955167887284673232130589264759206800,75972408000032772765505512281455900178930850517269955167887284673232130589264759206800,75972408000032772765505512281455900178930850517269955167887284673232130589264759206800,75972408000032772765505512281455900178930850517269955167887284673232130589264759206800,113958612000049159148258268422183850268396275775904932751830927009848195883897138810200,91166889600039327318606614737747080214717020620723946201464741607878556707117711048160,91166889600039327318606614737747080214717020620723946201464741607878556707117711048160,113958612000049159148258268422183850268396275775904932751830927009848195883897138810200,75972408000032772765505512281455900178930850517269955167887284673232130589264759206800,3798620400001638638275275614072795008946542525863497758394364233661606529463237960340,3798620400001638638275275614072795008946542525863497758394364233661606529463237960340,7597240800003277276550551228145590017893085051726995516788728467323213058926475920680,4748275500002048297844094517590993761183178157329372197992955292077008161829047450425,80821710638332736984580332214314787424394521826882931029667324120459713392834850220,499818473684426136615167843956946711703492437613618126104521609692316648613583942150,337487153061732705344475249126905274614106980157743501758623639225061882926120150,574176168715535484009315191816722277779143750800038193316813963893906630753400,14606333247891458491189216665237612185131540089195710427048311588034887962560515100,63824885509744848427958328416907713462624501899675872201017130244262902831200,1230446385984562083377350086447663359760506521977236152389163653679472718300,1065819726616788991244372225169727490527481541798646510970070767017199475,6072281066163681917913005326557926030712549257115945165573539018229300,12446579706571266105482492101814408264811727748181053717729298740545200,28817029444718196620894795004348413366235869428040010407063151610312800,1852008732833013440943460329137134277018710856535402007087665544650,8176356465659795558097950848492218682145295398204720453930066517190,318032527792764845494293482562113655334292213291878343846927211958292,1270426369542795209221294716759999101709094757838742868590767281888892,897389242534294126999835047246887298873634640124263871827769493376183152028742963030800]
def blockG2B3:Array (Array ℤ) := #[
  #[6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,1,0,0,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,-1,0,0,0,0,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[1,0,0,1,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,1,0,0,1,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,-1,0,1,0,0,0,0,0,0,1,0,94,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,1,0,0,0,-5,1,0,0,0,38,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,1,0,1,-1,0,0,0,0,-1,1481,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,-1,1,0,1,0,0,0,0,1,191,44671,0,0,0,0,0,0,0,0,0,0,0,0],
  #[-1,0,0,0,0,-1,0,0,0,0,0,0,1,0,14,0,0,0,332,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,-1,0,0,-1,0,-1,0,0,0,5,157,-492,0,159879,0,0,0,0,0,0,0,0,0,0],
  #[0,0,-1,0,0,0,0,0,0,0,0,-5,0,0,0,1,1,-22,0,-2112,1158572,0,0,0,0,0,0,0,0,0],
  #[0,0,1,0,0,0,0,0,0,0,5,0,0,-6,0,5,43,-946,0,-1474,51382,30762322,0,0,0,0,0,0,0,0],
  #[0,0,0,0,-1,0,0,0,0,0,0,5,0,1,0,-1,-1,-17750,0,1620,66963,527061,406710058,0,0,0,0,0,0,0],
  #[0,-1,0,0,0,0,0,0,-1,0,0,0,0,1,0,0,0,4443,0,123,51,942789,16191146,360190452,0,0,0,0,0,0],
  #[0,0,1,0,0,0,0,0,0,1,0,0,0,6,0,0,-152,382,-94,8245,54112,2889350,-12787956,-6954580,175665197,0,0,0,0,0],
  #[0,0,0,0,1,0,0,0,0,0,5,0,0,-1,-60,5,955,-3238,14,-6273,-2601,-4635789,21868886,3472162,23144407,16881082512,0,0,0,0],
  #[0,0,0,0,0,-1,0,0,0,0,0,5,0,0,15,-1,-1,17794,-27,-42067,63147,128980,34400841,-10835970,-4297812,3100308933,9907595955,0,0,0],
  #[0,1,0,0,0,0,0,1,0,0,-1,0,-6,-1,6,-1,-191,4202,8,1353,561,-13959333,22134556,18255330,14675943,1011730002,-595739570,1446662800,0,0],
  #[0,0,0,-1,0,0,0,0,1,0,0,0,1,0,-11,-24,-24,-3915,1,5894,8943,1774756,-206539407,31768414,-4237382,1500952901,1171456979,212616044,661392188,0],
  #[-1,0,0,0,0,0,-1,0,0,0,0,-1,1,0,-1,5,5,-110,-17,-10560,303681,-1001028,-1212561,-101349719,-8594627,-435431474,-576056638,134293457,106169989,1]]
def blockMat2B3 (i j:Fin 30):ℤ := quotientBlock quotNextA quotVal2 3 i j
def blockCheck2B3 (i:Fin 30):Prop :=
  intGramRow blockW2B3 blockG2B3 i.val=List.ofFn (fun j:Fin 30=>blockD2B3*blockMat2B3 i j)
instance blockDec2B3 (i:Fin 30):Decidable (blockCheck2B3 i) :=
  inferInstanceAs (Decidable (intGramRow blockW2B3 blockG2B3 i.val=List.ofFn (fun j:Fin 30=>blockD2B3*blockMat2B3 i j)))
theorem blockRow2B3_0:blockCheck2B3 0 := by decide +kernel
theorem blockRow2B3_1:blockCheck2B3 1 := by decide +kernel
theorem blockRow2B3_2:blockCheck2B3 2 := by decide +kernel
theorem blockRow2B3_3:blockCheck2B3 3 := by decide +kernel
theorem blockRow2B3_4:blockCheck2B3 4 := by decide +kernel
theorem blockRow2B3_5:blockCheck2B3 5 := by decide +kernel
theorem blockRow2B3_6:blockCheck2B3 6 := by decide +kernel
theorem blockRow2B3_7:blockCheck2B3 7 := by decide +kernel
theorem blockRow2B3_8:blockCheck2B3 8 := by decide +kernel
theorem blockRow2B3_9:blockCheck2B3 9 := by decide +kernel
theorem blockRow2B3_10:blockCheck2B3 10 := by decide +kernel
theorem blockRow2B3_11:blockCheck2B3 11 := by decide +kernel
theorem blockRow2B3_12:blockCheck2B3 12 := by decide +kernel
theorem blockRow2B3_13:blockCheck2B3 13 := by decide +kernel
theorem blockRow2B3_14:blockCheck2B3 14 := by decide +kernel
theorem blockRow2B3_15:blockCheck2B3 15 := by decide +kernel
theorem blockRow2B3_16:blockCheck2B3 16 := by decide +kernel
theorem blockRow2B3_17:blockCheck2B3 17 := by decide +kernel
theorem blockRow2B3_18:blockCheck2B3 18 := by decide +kernel
theorem blockRow2B3_19:blockCheck2B3 19 := by decide +kernel
theorem blockRow2B3_20:blockCheck2B3 20 := by decide +kernel
theorem blockRow2B3_21:blockCheck2B3 21 := by decide +kernel
theorem blockRow2B3_22:blockCheck2B3 22 := by decide +kernel
theorem blockRow2B3_23:blockCheck2B3 23 := by decide +kernel
theorem blockRow2B3_24:blockCheck2B3 24 := by decide +kernel
theorem blockRow2B3_25:blockCheck2B3 25 := by decide +kernel
theorem blockRow2B3_26:blockCheck2B3 26 := by decide +kernel
theorem blockRow2B3_27:blockCheck2B3 27 := by decide +kernel
theorem blockRow2B3_28:blockCheck2B3 28 := by decide +kernel
theorem blockRow2B3_29:blockCheck2B3 29 := by decide +kernel

theorem blockCert2B3 : Matrix.PosSemidef (fun i j=>(blockMat2B3 i j:ℂ)) := by
  apply intGram_row_certificate (K:=30) blockMat2B3 blockD2B3 (by decide) blockW2B3 blockG2B3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro i
  by_cases h0:i.val=0
  · have he : i=0 := Fin.ext h0
    rw [he]
    exact blockRow2B3_0
  by_cases h1:i.val=1
  · have he : i=1 := Fin.ext h1
    rw [he]
    exact blockRow2B3_1
  by_cases h2:i.val=2
  · have he : i=2 := Fin.ext h2
    rw [he]
    exact blockRow2B3_2
  by_cases h3:i.val=3
  · have he : i=3 := Fin.ext h3
    rw [he]
    exact blockRow2B3_3
  by_cases h4:i.val=4
  · have he : i=4 := Fin.ext h4
    rw [he]
    exact blockRow2B3_4
  by_cases h5:i.val=5
  · have he : i=5 := Fin.ext h5
    rw [he]
    exact blockRow2B3_5
  by_cases h6:i.val=6
  · have he : i=6 := Fin.ext h6
    rw [he]
    exact blockRow2B3_6
  by_cases h7:i.val=7
  · have he : i=7 := Fin.ext h7
    rw [he]
    exact blockRow2B3_7
  by_cases h8:i.val=8
  · have he : i=8 := Fin.ext h8
    rw [he]
    exact blockRow2B3_8
  by_cases h9:i.val=9
  · have he : i=9 := Fin.ext h9
    rw [he]
    exact blockRow2B3_9
  by_cases h10:i.val=10
  · have he : i=10 := Fin.ext h10
    rw [he]
    exact blockRow2B3_10
  by_cases h11:i.val=11
  · have he : i=11 := Fin.ext h11
    rw [he]
    exact blockRow2B3_11
  by_cases h12:i.val=12
  · have he : i=12 := Fin.ext h12
    rw [he]
    exact blockRow2B3_12
  by_cases h13:i.val=13
  · have he : i=13 := Fin.ext h13
    rw [he]
    exact blockRow2B3_13
  by_cases h14:i.val=14
  · have he : i=14 := Fin.ext h14
    rw [he]
    exact blockRow2B3_14
  by_cases h15:i.val=15
  · have he : i=15 := Fin.ext h15
    rw [he]
    exact blockRow2B3_15
  by_cases h16:i.val=16
  · have he : i=16 := Fin.ext h16
    rw [he]
    exact blockRow2B3_16
  by_cases h17:i.val=17
  · have he : i=17 := Fin.ext h17
    rw [he]
    exact blockRow2B3_17
  by_cases h18:i.val=18
  · have he : i=18 := Fin.ext h18
    rw [he]
    exact blockRow2B3_18
  by_cases h19:i.val=19
  · have he : i=19 := Fin.ext h19
    rw [he]
    exact blockRow2B3_19
  by_cases h20:i.val=20
  · have he : i=20 := Fin.ext h20
    rw [he]
    exact blockRow2B3_20
  by_cases h21:i.val=21
  · have he : i=21 := Fin.ext h21
    rw [he]
    exact blockRow2B3_21
  by_cases h22:i.val=22
  · have he : i=22 := Fin.ext h22
    rw [he]
    exact blockRow2B3_22
  by_cases h23:i.val=23
  · have he : i=23 := Fin.ext h23
    rw [he]
    exact blockRow2B3_23
  by_cases h24:i.val=24
  · have he : i=24 := Fin.ext h24
    rw [he]
    exact blockRow2B3_24
  by_cases h25:i.val=25
  · have he : i=25 := Fin.ext h25
    rw [he]
    exact blockRow2B3_25
  by_cases h26:i.val=26
  · have he : i=26 := Fin.ext h26
    rw [he]
    exact blockRow2B3_26
  by_cases h27:i.val=27
  · have he : i=27 := Fin.ext h27
    rw [he]
    exact blockRow2B3_27
  by_cases h28:i.val=28
  · have he : i=28 := Fin.ext h28
    rw [he]
    exact blockRow2B3_28
  have he : i=29 := Fin.ext (by omega)
  rw [he]
  exact blockRow2B3_29

theorem blockPSD2B3 : Matrix.PosSemidef (fun i j=>(orbitIntBlock orbitIdxA signFlip5 orbitSign2 3 i j:ℂ)) := by
  simpa only [blockQuot2_actual,blockMat2B3] using blockCert2B3
#print axioms blockPSD2B3
end Pancake
