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

def blockD2B2:ℤ := 88156408165792398556036574262777606940433461769555436918048784168467066639329153055170158080
def blockW2B2:Array ℤ := #[22039102041448099639009143565694401735108365442388859229512196042116766659832288263792539520,22039102041448099639009143565694401735108365442388859229512196042116766659832288263792539520,22039102041448099639009143565694401735108365442388859229512196042116766659832288263792539520,22039102041448099639009143565694401735108365442388859229512196042116766659832288263792539520,22039102041448099639009143565694401735108365442388859229512196042116766659832288263792539520,14692734694298733092672762377129601156738910294925906153008130694744511106554858842528359680,17631281633158479711207314852555521388086692353911087383609756833693413327865830611034031616,17631281633158479711207314852555521388086692353911087383609756833693413327865830611034031616,14692734694298733092672762377129601156738910294925906153008130694744511106554858842528359680,22039102041448099639009143565694401735108365442388859229512196042116766659832288263792539520,734636734714936654633638118856480057836945514746295307650406534737225555327742942126417984,734636734714936654633638118856480057836945514746295307650406534737225555327742942126417984,1574221574389149974214938826121028695364883245884918516393728288722626189988020590270895680,2203910204144809963900914356569440173510836544238885922951219604211676665983228826379253952,1995211120898795911552520692168604176634833011260986712793065004718157401759214943309120,96662728251965349293899752481115797083808620361354645743474544044371783595755650279791840,29935809306895431803623336166341219288884676482302460744340211844029663547771957348960,22483437334585613513804325964185872913156658325888537681907048059078914425498994560,359651790033259348863544502450993027547909813188675716469136181107994038085352049866880,2462869116867781133107237524942185129404131967725374674110786218243880982784094720,12439352527498008000084576371857828292419573419980732976285515328329206877271936,419219579644669318438676891515903731628538755183734860764939257438025114865856,3777747848411012889734906080215065011221118349756188472487155340525670301647,503915771886753717557468411983658055968029349920401597066441572380834291385,1307568631318438659901769831529604004738502969873551783969796049724424088320,37056546751760327644568456212512957733920436645756631200943288514504960,483201626880483387296548249579359680587574890377517632136742574497594880,1370397542468915246129101116244774714055181356322402160979290151770928640,633538143192348578100457753864124806038440130489621446254750642050053038080,159756822533281014307815840364709880975390349515461289683281375370676028666257611158021570560]
def blockG2B2:Array (Array ℤ) := #[
  #[4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,-1,0,0,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,1,0,0,0,0,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[-1,0,0,1,0,0,0,0,0,0,0,0,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,-1,0,0,1,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,1,0,1,0,0,0,0,0,0,-1,0,263,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,1,0,0,0,5,-1,0,0,0,38,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,1,0,-1,1,0,0,0,0,-1,3229,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,1,1,0,1,0,0,0,0,-1,-191,101191,0,0,0,0,0,0,0,0,0,0,0,0],
  #[1,0,0,0,0,-1,0,0,0,0,0,0,1,0,31,0,0,0,932,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,-1,0,0,1,0,1,0,0,0,5,233,798,0,353729,0,0,0,0,0,0,0,0,0,0],
  #[0,0,1,0,0,0,0,0,0,0,0,-5,0,0,0,-1,-1,-45,0,4780,5008705,0,0,0,0,0,0,0,0,0],
  #[0,0,-1,0,0,0,0,0,0,0,5,0,0,4,0,-5,-43,-1935,0,3158,345323,20992148,0,0,0,0,0,0,0,0],
  #[0,0,0,0,1,0,0,0,0,0,0,5,0,-1,0,1,1,-38703,0,-3982,296450,724291,222327936,0,0,0,0,0,0,0],
  #[0,1,0,0,0,0,0,0,-1,0,0,0,0,1,0,0,0,6458,0,-133,130,-969761,9663284,786868028,0,0,0,0,0,0],
  #[0,0,-1,0,0,0,0,0,0,1,0,0,0,-4,0,0,228,573,263,-27135,358975,1387554,-12305121,24554613,342726342,0,0,0,0,0],
  #[0,0,0,0,-1,0,0,0,0,0,5,0,0,1,168,-5,869,357,-31,-4191,-6542,-3227529,30925133,-11848657,20133908,59582062186,0,0,0,0],
  #[0,0,0,0,0,1,0,0,0,0,0,5,0,0,-28,1,1,38793,49,-106769,317130,186410,15503035,-15531095,-28760110,3671769886,18372202311,0,0,0],
  #[0,-1,0,0,0,0,0,1,0,0,1,0,4,-1,12,-1,-191,-8595,-21,2261,-2210,-9559329,-7915009,55217045,-1661395,-5790228149,1307890641,10504305681,0,0],
  #[0,0,0,1,0,0,0,0,1,0,0,0,-1,0,-45,-24,-24,-7538,13,13662,-39950,-1351430,-109184005,48492905,-10636685,7223370731,1734632676,-424990387,423900322,0],
  #[1,0,0,0,0,0,-1,0,0,0,0,1,1,0,3,5,5,225,-71,-23900,1486150,-427850,-11365335,-221828445,2031903,-121077963,-1805200243,-65192997,64737513,1]]
def blockMat2B2 (i j:Fin 30):ℤ := quotientBlock quotNextA quotVal2 2 i j
def blockCheck2B2 (i:Fin 30):Prop :=
  intGramRow blockW2B2 blockG2B2 i.val=List.ofFn (fun j:Fin 30=>blockD2B2*blockMat2B2 i j)
instance blockDec2B2 (i:Fin 30):Decidable (blockCheck2B2 i) :=
  inferInstanceAs (Decidable (intGramRow blockW2B2 blockG2B2 i.val=List.ofFn (fun j:Fin 30=>blockD2B2*blockMat2B2 i j)))
theorem blockRow2B2_0:blockCheck2B2 0 := by decide +kernel
theorem blockRow2B2_1:blockCheck2B2 1 := by decide +kernel
theorem blockRow2B2_2:blockCheck2B2 2 := by decide +kernel
theorem blockRow2B2_3:blockCheck2B2 3 := by decide +kernel
theorem blockRow2B2_4:blockCheck2B2 4 := by decide +kernel
theorem blockRow2B2_5:blockCheck2B2 5 := by decide +kernel
theorem blockRow2B2_6:blockCheck2B2 6 := by decide +kernel
theorem blockRow2B2_7:blockCheck2B2 7 := by decide +kernel
theorem blockRow2B2_8:blockCheck2B2 8 := by decide +kernel
theorem blockRow2B2_9:blockCheck2B2 9 := by decide +kernel
theorem blockRow2B2_10:blockCheck2B2 10 := by decide +kernel
theorem blockRow2B2_11:blockCheck2B2 11 := by decide +kernel
theorem blockRow2B2_12:blockCheck2B2 12 := by decide +kernel
theorem blockRow2B2_13:blockCheck2B2 13 := by decide +kernel
theorem blockRow2B2_14:blockCheck2B2 14 := by decide +kernel
theorem blockRow2B2_15:blockCheck2B2 15 := by decide +kernel
theorem blockRow2B2_16:blockCheck2B2 16 := by decide +kernel
theorem blockRow2B2_17:blockCheck2B2 17 := by decide +kernel
theorem blockRow2B2_18:blockCheck2B2 18 := by decide +kernel
theorem blockRow2B2_19:blockCheck2B2 19 := by decide +kernel
theorem blockRow2B2_20:blockCheck2B2 20 := by decide +kernel
theorem blockRow2B2_21:blockCheck2B2 21 := by decide +kernel
theorem blockRow2B2_22:blockCheck2B2 22 := by decide +kernel
theorem blockRow2B2_23:blockCheck2B2 23 := by decide +kernel
theorem blockRow2B2_24:blockCheck2B2 24 := by decide +kernel
theorem blockRow2B2_25:blockCheck2B2 25 := by decide +kernel
theorem blockRow2B2_26:blockCheck2B2 26 := by decide +kernel
theorem blockRow2B2_27:blockCheck2B2 27 := by decide +kernel
theorem blockRow2B2_28:blockCheck2B2 28 := by decide +kernel
theorem blockRow2B2_29:blockCheck2B2 29 := by decide +kernel

theorem blockCert2B2 : Matrix.PosSemidef (fun i j=>(blockMat2B2 i j:ℂ)) := by
  apply intGram_row_certificate (K:=30) blockMat2B2 blockD2B2 (by decide) blockW2B2 blockG2B2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro i
  by_cases h0:i.val=0
  · have he : i=0 := Fin.ext h0
    rw [he]
    exact blockRow2B2_0
  by_cases h1:i.val=1
  · have he : i=1 := Fin.ext h1
    rw [he]
    exact blockRow2B2_1
  by_cases h2:i.val=2
  · have he : i=2 := Fin.ext h2
    rw [he]
    exact blockRow2B2_2
  by_cases h3:i.val=3
  · have he : i=3 := Fin.ext h3
    rw [he]
    exact blockRow2B2_3
  by_cases h4:i.val=4
  · have he : i=4 := Fin.ext h4
    rw [he]
    exact blockRow2B2_4
  by_cases h5:i.val=5
  · have he : i=5 := Fin.ext h5
    rw [he]
    exact blockRow2B2_5
  by_cases h6:i.val=6
  · have he : i=6 := Fin.ext h6
    rw [he]
    exact blockRow2B2_6
  by_cases h7:i.val=7
  · have he : i=7 := Fin.ext h7
    rw [he]
    exact blockRow2B2_7
  by_cases h8:i.val=8
  · have he : i=8 := Fin.ext h8
    rw [he]
    exact blockRow2B2_8
  by_cases h9:i.val=9
  · have he : i=9 := Fin.ext h9
    rw [he]
    exact blockRow2B2_9
  by_cases h10:i.val=10
  · have he : i=10 := Fin.ext h10
    rw [he]
    exact blockRow2B2_10
  by_cases h11:i.val=11
  · have he : i=11 := Fin.ext h11
    rw [he]
    exact blockRow2B2_11
  by_cases h12:i.val=12
  · have he : i=12 := Fin.ext h12
    rw [he]
    exact blockRow2B2_12
  by_cases h13:i.val=13
  · have he : i=13 := Fin.ext h13
    rw [he]
    exact blockRow2B2_13
  by_cases h14:i.val=14
  · have he : i=14 := Fin.ext h14
    rw [he]
    exact blockRow2B2_14
  by_cases h15:i.val=15
  · have he : i=15 := Fin.ext h15
    rw [he]
    exact blockRow2B2_15
  by_cases h16:i.val=16
  · have he : i=16 := Fin.ext h16
    rw [he]
    exact blockRow2B2_16
  by_cases h17:i.val=17
  · have he : i=17 := Fin.ext h17
    rw [he]
    exact blockRow2B2_17
  by_cases h18:i.val=18
  · have he : i=18 := Fin.ext h18
    rw [he]
    exact blockRow2B2_18
  by_cases h19:i.val=19
  · have he : i=19 := Fin.ext h19
    rw [he]
    exact blockRow2B2_19
  by_cases h20:i.val=20
  · have he : i=20 := Fin.ext h20
    rw [he]
    exact blockRow2B2_20
  by_cases h21:i.val=21
  · have he : i=21 := Fin.ext h21
    rw [he]
    exact blockRow2B2_21
  by_cases h22:i.val=22
  · have he : i=22 := Fin.ext h22
    rw [he]
    exact blockRow2B2_22
  by_cases h23:i.val=23
  · have he : i=23 := Fin.ext h23
    rw [he]
    exact blockRow2B2_23
  by_cases h24:i.val=24
  · have he : i=24 := Fin.ext h24
    rw [he]
    exact blockRow2B2_24
  by_cases h25:i.val=25
  · have he : i=25 := Fin.ext h25
    rw [he]
    exact blockRow2B2_25
  by_cases h26:i.val=26
  · have he : i=26 := Fin.ext h26
    rw [he]
    exact blockRow2B2_26
  by_cases h27:i.val=27
  · have he : i=27 := Fin.ext h27
    rw [he]
    exact blockRow2B2_27
  by_cases h28:i.val=28
  · have he : i=28 := Fin.ext h28
    rw [he]
    exact blockRow2B2_28
  have he : i=29 := Fin.ext (by omega)
  rw [he]
  exact blockRow2B2_29

theorem blockPSD2B2 : Matrix.PosSemidef (fun i j=>(orbitIntBlock orbitIdxA signFlip5 orbitSign2 2 i j:ℂ)) := by
  simpa only [blockQuot2_actual,blockMat2B2] using blockCert2B2
#print axioms blockPSD2B2
end Pancake
