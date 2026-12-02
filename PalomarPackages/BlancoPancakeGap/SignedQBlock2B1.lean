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

def blockD2B1:ℤ := 191254407573040208553190699215984553613851756760668919913346281735394562847745823347490400
def blockW2B1:Array ℤ := #[31875734595506701425531783202664092268975292793444819985557713622565760474624303891248400,31875734595506701425531783202664092268975292793444819985557713622565760474624303891248400,31875734595506701425531783202664092268975292793444819985557713622565760474624303891248400,31875734595506701425531783202664092268975292793444819985557713622565760474624303891248400,31875734595506701425531783202664092268975292793444819985557713622565760474624303891248400,31875734595506701425531783202664092268975292793444819985557713622565760474624303891248400,38250881514608041710638139843196910722770351352133783982669256347078912569549164669498080,38250881514608041710638139843196910722770351352133783982669256347078912569549164669498080,31875734595506701425531783202664092268975292793444819985557713622565760474624303891248400,31875734595506701425531783202664092268975292793444819985557713622565760474624303891248400,1593786729775335071276589160133204613448764639672240999277885681128288023731215194562420,1593786729775335071276589160133204613448764639672240999277885681128288023731215194562420,1448897027068486428433262872848367830407967854247491817525350619207534567028377449602200,1992233412219168839095736450166505766810955799590301249097357101410360029664018993203025,2999786805524816622015037003826848510161424128876794653261595484901727882046330123400,92662019172984597167243555821697942642370037190246569725458469833040001379721813637350,12386314553266220714776574765632661762113358800995397637409232700580136529838499350,36335893422734854054809163250252725867845164991322288061713535688698722252903225,29190233146068407898838629306468948964263088638685732587507063756928352082989289277700,3850430169773211937958090999265416975471332766266017493515007160178975610492925,10260207410440386775909013260235052383316828964369396303271413824999599968842,11122001377890333897163113839749005046983887938778621646805189657232272767,252704307786983750143454357501223528388830535764564380815381711561159800,147790410724882206171471588480058956782673373606723689154321862548922219380,1816383524759841863642806460867319384192983359299807612153880188658103120,27302971314028822233693978295709496915754386930607984512589998926400,10819986459789672207040453014574815851124828407850563848743896306400,8716762008079060312900715447800931798833993170200731136458095807762600,33835953842418254846244379238348285610910138300680284187602593383579514200,264195027723560866226471063000733874019294429769886832555741760253811197682437922874388800]
def blockG2B1:Array (Array ℤ) := #[
  #[6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,1,0,0,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,1,0,0,0,0,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[1,0,0,1,0,0,0,0,0,0,0,0,22,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,1,0,0,1,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,1,0,1,0,0,0,0,0,0,-1,0,483,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,1,0,0,0,5,-1,0,0,0,86,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,1,0,1,-1,0,0,0,0,1,7481,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,1,1,0,-1,0,0,0,0,1,-431,117264,0,0,0,0,0,0,0,0,0,0,0,0],
  #[1,0,0,0,0,1,0,0,0,0,0,0,-1,0,-23,0,0,0,104,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,1,0,0,1,0,-1,0,0,0,-5,-339,-316,0,282388,0,0,0,0,0,0,0,0,0,0],
  #[0,0,1,0,0,0,0,0,0,0,0,5,0,0,0,1,-1,-23,0,7751,5500825,0,0,0,0,0,0,0,0,0],
  #[0,0,1,0,0,0,0,0,0,0,5,0,0,6,0,-5,91,2093,0,-1757,-555587,195380266,0,0,0,0,0,0,0,0],
  #[0,0,0,0,1,0,0,0,0,0,0,5,0,-1,0,1,-1,44863,0,8225,-711297,2304121,1291209926,0,0,0,0,0,0,0],
  #[0,1,0,0,0,0,0,0,1,0,0,0,0,-1,0,0,0,-7481,0,-79,-69,5762217,30822346,46102680,0,0,0,0,0,0],
  #[0,0,1,0,0,0,0,0,0,1,0,0,0,6,0,0,-344,-431,63,-30649,-548651,-49014982,33326877,2158673,397200587,0,0,0,0,0],
  #[0,0,0,0,1,0,0,0,0,0,5,0,0,-1,132,-5,2155,4679,3,6241,5451,-15149143,-124963957,179901,12745809,117964264819,0,0,0,0],
  #[0,0,0,0,0,1,0,0,0,0,0,5,0,0,-22,1,-1,44863,-11,184121,-804309,-2893088,-382161159,2262047,54122423,-4878059658,149842244519,0,0,0],
  #[0,1,0,0,0,0,0,1,0,0,-1,0,6,-1,6,1,-431,-9913,3,-1343,-1173,-78068711,49353943,-4688347,-51560113,2094781072,16981893236,6442800304,0,0],
  #[0,0,0,1,0,0,0,0,1,0,0,0,-1,0,-23,24,-24,-8033,-1,10049,-44841,5324288,-555221589,-4413707,15982687,1612300207,-31944893653,351931610,102726274,0],
  #[1,0,0,0,0,0,1,0,0,0,0,-1,-1,0,-1,-5,5,115,-11,-38755,-3218757,-9637024,-42205761,-27928365,2177535,-702749697,6292869084,-322964883,-3193791,1]]
def blockMat2B1 (i j:Fin 30):ℤ := quotientBlock quotNextA quotVal2 1 i j
def blockCheck2B1 (i:Fin 30):Prop :=
  intGramRow blockW2B1 blockG2B1 i.val=List.ofFn (fun j:Fin 30=>blockD2B1*blockMat2B1 i j)
instance blockDec2B1 (i:Fin 30):Decidable (blockCheck2B1 i) :=
  inferInstanceAs (Decidable (intGramRow blockW2B1 blockG2B1 i.val=List.ofFn (fun j:Fin 30=>blockD2B1*blockMat2B1 i j)))
theorem blockRow2B1_0:blockCheck2B1 0 := by decide +kernel
theorem blockRow2B1_1:blockCheck2B1 1 := by decide +kernel
theorem blockRow2B1_2:blockCheck2B1 2 := by decide +kernel
theorem blockRow2B1_3:blockCheck2B1 3 := by decide +kernel
theorem blockRow2B1_4:blockCheck2B1 4 := by decide +kernel
theorem blockRow2B1_5:blockCheck2B1 5 := by decide +kernel
theorem blockRow2B1_6:blockCheck2B1 6 := by decide +kernel
theorem blockRow2B1_7:blockCheck2B1 7 := by decide +kernel
theorem blockRow2B1_8:blockCheck2B1 8 := by decide +kernel
theorem blockRow2B1_9:blockCheck2B1 9 := by decide +kernel
theorem blockRow2B1_10:blockCheck2B1 10 := by decide +kernel
theorem blockRow2B1_11:blockCheck2B1 11 := by decide +kernel
theorem blockRow2B1_12:blockCheck2B1 12 := by decide +kernel
theorem blockRow2B1_13:blockCheck2B1 13 := by decide +kernel
theorem blockRow2B1_14:blockCheck2B1 14 := by decide +kernel
theorem blockRow2B1_15:blockCheck2B1 15 := by decide +kernel
theorem blockRow2B1_16:blockCheck2B1 16 := by decide +kernel
theorem blockRow2B1_17:blockCheck2B1 17 := by decide +kernel
theorem blockRow2B1_18:blockCheck2B1 18 := by decide +kernel
theorem blockRow2B1_19:blockCheck2B1 19 := by decide +kernel
theorem blockRow2B1_20:blockCheck2B1 20 := by decide +kernel
theorem blockRow2B1_21:blockCheck2B1 21 := by decide +kernel
theorem blockRow2B1_22:blockCheck2B1 22 := by decide +kernel
theorem blockRow2B1_23:blockCheck2B1 23 := by decide +kernel
theorem blockRow2B1_24:blockCheck2B1 24 := by decide +kernel
theorem blockRow2B1_25:blockCheck2B1 25 := by decide +kernel
theorem blockRow2B1_26:blockCheck2B1 26 := by decide +kernel
theorem blockRow2B1_27:blockCheck2B1 27 := by decide +kernel
theorem blockRow2B1_28:blockCheck2B1 28 := by decide +kernel
theorem blockRow2B1_29:blockCheck2B1 29 := by decide +kernel

theorem blockCert2B1 : Matrix.PosSemidef (fun i j=>(blockMat2B1 i j:ℂ)) := by
  apply intGram_row_certificate (K:=30) blockMat2B1 blockD2B1 (by decide) blockW2B1 blockG2B1
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro i
  by_cases h0:i.val=0
  · have he : i=0 := Fin.ext h0
    rw [he]
    exact blockRow2B1_0
  by_cases h1:i.val=1
  · have he : i=1 := Fin.ext h1
    rw [he]
    exact blockRow2B1_1
  by_cases h2:i.val=2
  · have he : i=2 := Fin.ext h2
    rw [he]
    exact blockRow2B1_2
  by_cases h3:i.val=3
  · have he : i=3 := Fin.ext h3
    rw [he]
    exact blockRow2B1_3
  by_cases h4:i.val=4
  · have he : i=4 := Fin.ext h4
    rw [he]
    exact blockRow2B1_4
  by_cases h5:i.val=5
  · have he : i=5 := Fin.ext h5
    rw [he]
    exact blockRow2B1_5
  by_cases h6:i.val=6
  · have he : i=6 := Fin.ext h6
    rw [he]
    exact blockRow2B1_6
  by_cases h7:i.val=7
  · have he : i=7 := Fin.ext h7
    rw [he]
    exact blockRow2B1_7
  by_cases h8:i.val=8
  · have he : i=8 := Fin.ext h8
    rw [he]
    exact blockRow2B1_8
  by_cases h9:i.val=9
  · have he : i=9 := Fin.ext h9
    rw [he]
    exact blockRow2B1_9
  by_cases h10:i.val=10
  · have he : i=10 := Fin.ext h10
    rw [he]
    exact blockRow2B1_10
  by_cases h11:i.val=11
  · have he : i=11 := Fin.ext h11
    rw [he]
    exact blockRow2B1_11
  by_cases h12:i.val=12
  · have he : i=12 := Fin.ext h12
    rw [he]
    exact blockRow2B1_12
  by_cases h13:i.val=13
  · have he : i=13 := Fin.ext h13
    rw [he]
    exact blockRow2B1_13
  by_cases h14:i.val=14
  · have he : i=14 := Fin.ext h14
    rw [he]
    exact blockRow2B1_14
  by_cases h15:i.val=15
  · have he : i=15 := Fin.ext h15
    rw [he]
    exact blockRow2B1_15
  by_cases h16:i.val=16
  · have he : i=16 := Fin.ext h16
    rw [he]
    exact blockRow2B1_16
  by_cases h17:i.val=17
  · have he : i=17 := Fin.ext h17
    rw [he]
    exact blockRow2B1_17
  by_cases h18:i.val=18
  · have he : i=18 := Fin.ext h18
    rw [he]
    exact blockRow2B1_18
  by_cases h19:i.val=19
  · have he : i=19 := Fin.ext h19
    rw [he]
    exact blockRow2B1_19
  by_cases h20:i.val=20
  · have he : i=20 := Fin.ext h20
    rw [he]
    exact blockRow2B1_20
  by_cases h21:i.val=21
  · have he : i=21 := Fin.ext h21
    rw [he]
    exact blockRow2B1_21
  by_cases h22:i.val=22
  · have he : i=22 := Fin.ext h22
    rw [he]
    exact blockRow2B1_22
  by_cases h23:i.val=23
  · have he : i=23 := Fin.ext h23
    rw [he]
    exact blockRow2B1_23
  by_cases h24:i.val=24
  · have he : i=24 := Fin.ext h24
    rw [he]
    exact blockRow2B1_24
  by_cases h25:i.val=25
  · have he : i=25 := Fin.ext h25
    rw [he]
    exact blockRow2B1_25
  by_cases h26:i.val=26
  · have he : i=26 := Fin.ext h26
    rw [he]
    exact blockRow2B1_26
  by_cases h27:i.val=27
  · have he : i=27 := Fin.ext h27
    rw [he]
    exact blockRow2B1_27
  by_cases h28:i.val=28
  · have he : i=28 := Fin.ext h28
    rw [he]
    exact blockRow2B1_28
  have he : i=29 := Fin.ext (by omega)
  rw [he]
  exact blockRow2B1_29

theorem blockPSD2B1 : Matrix.PosSemidef (fun i j=>(orbitIntBlock orbitIdxA signFlip5 orbitSign2 1 i j:ℂ)) := by
  simpa only [blockQuot2_actual,blockMat2B1] using blockCert2B1
#print axioms blockPSD2B1
end Pancake
