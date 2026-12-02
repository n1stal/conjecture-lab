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

def blockD2B0:ℤ := 5626312668968051208868903242038543200394305020448093624401202280160
def blockW2B0:Array ℤ := #[1406578167242012802217225810509635800098576255112023406100300570040,1406578167242012802217225810509635800098576255112023406100300570040,1406578167242012802217225810509635800098576255112023406100300570040,1406578167242012802217225810509635800098576255112023406100300570040,1406578167242012802217225810509635800098576255112023406100300570040,1406578167242012802217225810509635800098576255112023406100300570040,1125262533793610241773780648407708640078861004089618724880240456032,1125262533793610241773780648407708640078861004089618724880240456032,1406578167242012802217225810509635800098576255112023406100300570040,1406578167242012802217225810509635800098576255112023406100300570040,46885938908067093407240860350321193336619208503734113536676685668,46885938908067093407240860350321193336619208503734113536676685668,234429694540335467036204301751605966683096042518670567683383428340,140657816724201280221722581050963580009857625511202340610030057004,2824454151088379120918124117489228514254169186971934550402209980,2725926680701575198095398857576813566082512122310122880039342190,856940169978489530995095522658539316593056310062911939653990,13829396625661493650887261202596055775380529680129560294660,564890830217675824183624823497845702850833837394386910080441996,33255369030789374804187258071405861223247170149294794983480,100693454315277713381853310482155892336298246295452070580,313243178469873896378543310906378816788998595212797396,71910712069944063925618239904576318052022544257128865,95854087282146329448356774430958791705215072073703867,1034796065089022467983631930761559079249484590952558032,2881954411918787784889209156741379956647175216752016,1461287901160885121684146140756354069396700364321598,3431721653490986055143247922774275196492122144472002,9243286490386897338867093950522959462741414483152023980127558737920]
def blockG2B0:Array (Array ℤ) := #[
  #[4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,-1,0,0,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,-1,0,0,0,0,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[-1,0,0,1,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,-1,0,0,1,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,-1,0,1,0,0,0,0,0,0,1,0,83,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,1,0,0,0,-5,1,0,0,0,86,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,1,0,-1,1,0,0,0,0,1,3181,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,-1,1,0,-1,0,0,0,0,-1,431,31974,0,0,0,0,0,0,0,0,0,0,0],
  #[-1,0,0,0,0,1,0,0,0,0,0,0,-1,0,-5,0,0,0,120,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,1,0,0,-1,0,1,0,0,0,-5,-511,396,0,15874,0,0,0,0,0,0,0,0,0],
  #[0,0,-1,0,0,0,0,0,0,0,0,5,0,0,0,-1,1,-7,0,-469,293329,0,0,0,0,0,0,0,0],
  #[0,0,-1,0,0,0,0,0,0,0,5,0,0,-4,0,5,-91,637,0,47,-47131,6123324,0,0,0,0,0,0,0],
  #[0,0,0,0,-1,0,0,0,0,0,0,5,0,1,0,-1,1,12717,0,-601,-40053,143459,12777416,0,0,0,0,0,0],
  #[0,-1,0,0,0,0,0,0,1,0,0,0,0,-1,0,0,0,-3181,0,33,7,-278729,776320,9187560,0,0,0,0,0],
  #[0,0,-1,0,0,0,0,0,0,1,0,0,0,-4,0,0,516,-431,-83,3097,-46003,-2000026,657605,-904193,2367167,0,0,0,0],
  #[0,0,0,0,-1,0,0,0,0,0,5,0,0,1,-24,5,1973,-1087,-5,1777,1339,-266231,-1405313,165893,-332093,54981502,0,0,0],
  #[0,0,0,0,0,-1,0,0,0,0,0,5,0,0,6,-1,1,12717,22,10057,-34425,-144630,-3638016,839016,26838,-1902979,70027960,0,0],
  #[0,-1,0,0,0,0,0,1,0,0,1,0,-4,-1,4,1,-431,3017,-13,-363,-77,-3387219,-263589,-1924839,-1307592,1228711,-3294693,35118147,0],
  #[0,0,0,-1,0,0,0,0,1,0,0,0,1,0,-7,24,-24,-3013,2,631,2539,-151910,-5443100,-1418492,29591,-8635456,-8580937,4927063,1],
  #[-1,0,0,0,0,0,1,0,0,0,0,1,-1,0,1,-5,5,-35,-24,-2345,-200125,-457350,-1170336,-6358528,-1059575,-1228711,3294693,-35118147,0]]
def blockMat2B0 (i j:Fin 30):ℤ := quotientBlock quotNextA quotVal2 0 i j
def blockCheck2B0 (i:Fin 30):Prop :=
  intGramRow blockW2B0 blockG2B0 i.val=List.ofFn (fun j:Fin 30=>blockD2B0*blockMat2B0 i j)
instance blockDec2B0 (i:Fin 30):Decidable (blockCheck2B0 i) :=
  inferInstanceAs (Decidable (intGramRow blockW2B0 blockG2B0 i.val=List.ofFn (fun j:Fin 30=>blockD2B0*blockMat2B0 i j)))
theorem blockRow2B0_0:blockCheck2B0 0 := by decide +kernel
theorem blockRow2B0_1:blockCheck2B0 1 := by decide +kernel
theorem blockRow2B0_2:blockCheck2B0 2 := by decide +kernel
theorem blockRow2B0_3:blockCheck2B0 3 := by decide +kernel
theorem blockRow2B0_4:blockCheck2B0 4 := by decide +kernel
theorem blockRow2B0_5:blockCheck2B0 5 := by decide +kernel
theorem blockRow2B0_6:blockCheck2B0 6 := by decide +kernel
theorem blockRow2B0_7:blockCheck2B0 7 := by decide +kernel
theorem blockRow2B0_8:blockCheck2B0 8 := by decide +kernel
theorem blockRow2B0_9:blockCheck2B0 9 := by decide +kernel
theorem blockRow2B0_10:blockCheck2B0 10 := by decide +kernel
theorem blockRow2B0_11:blockCheck2B0 11 := by decide +kernel
theorem blockRow2B0_12:blockCheck2B0 12 := by decide +kernel
theorem blockRow2B0_13:blockCheck2B0 13 := by decide +kernel
theorem blockRow2B0_14:blockCheck2B0 14 := by decide +kernel
theorem blockRow2B0_15:blockCheck2B0 15 := by decide +kernel
theorem blockRow2B0_16:blockCheck2B0 16 := by decide +kernel
theorem blockRow2B0_17:blockCheck2B0 17 := by decide +kernel
theorem blockRow2B0_18:blockCheck2B0 18 := by decide +kernel
theorem blockRow2B0_19:blockCheck2B0 19 := by decide +kernel
theorem blockRow2B0_20:blockCheck2B0 20 := by decide +kernel
theorem blockRow2B0_21:blockCheck2B0 21 := by decide +kernel
theorem blockRow2B0_22:blockCheck2B0 22 := by decide +kernel
theorem blockRow2B0_23:blockCheck2B0 23 := by decide +kernel
theorem blockRow2B0_24:blockCheck2B0 24 := by decide +kernel
theorem blockRow2B0_25:blockCheck2B0 25 := by decide +kernel
theorem blockRow2B0_26:blockCheck2B0 26 := by decide +kernel
theorem blockRow2B0_27:blockCheck2B0 27 := by decide +kernel
theorem blockRow2B0_28:blockCheck2B0 28 := by decide +kernel
theorem blockRow2B0_29:blockCheck2B0 29 := by decide +kernel

theorem blockCert2B0 : Matrix.PosSemidef (fun i j=>(blockMat2B0 i j:ℂ)) := by
  apply intGram_row_certificate (K:=29) blockMat2B0 blockD2B0 (by decide) blockW2B0 blockG2B0
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro i
  by_cases h0:i.val=0
  · have he : i=0 := Fin.ext h0
    rw [he]
    exact blockRow2B0_0
  by_cases h1:i.val=1
  · have he : i=1 := Fin.ext h1
    rw [he]
    exact blockRow2B0_1
  by_cases h2:i.val=2
  · have he : i=2 := Fin.ext h2
    rw [he]
    exact blockRow2B0_2
  by_cases h3:i.val=3
  · have he : i=3 := Fin.ext h3
    rw [he]
    exact blockRow2B0_3
  by_cases h4:i.val=4
  · have he : i=4 := Fin.ext h4
    rw [he]
    exact blockRow2B0_4
  by_cases h5:i.val=5
  · have he : i=5 := Fin.ext h5
    rw [he]
    exact blockRow2B0_5
  by_cases h6:i.val=6
  · have he : i=6 := Fin.ext h6
    rw [he]
    exact blockRow2B0_6
  by_cases h7:i.val=7
  · have he : i=7 := Fin.ext h7
    rw [he]
    exact blockRow2B0_7
  by_cases h8:i.val=8
  · have he : i=8 := Fin.ext h8
    rw [he]
    exact blockRow2B0_8
  by_cases h9:i.val=9
  · have he : i=9 := Fin.ext h9
    rw [he]
    exact blockRow2B0_9
  by_cases h10:i.val=10
  · have he : i=10 := Fin.ext h10
    rw [he]
    exact blockRow2B0_10
  by_cases h11:i.val=11
  · have he : i=11 := Fin.ext h11
    rw [he]
    exact blockRow2B0_11
  by_cases h12:i.val=12
  · have he : i=12 := Fin.ext h12
    rw [he]
    exact blockRow2B0_12
  by_cases h13:i.val=13
  · have he : i=13 := Fin.ext h13
    rw [he]
    exact blockRow2B0_13
  by_cases h14:i.val=14
  · have he : i=14 := Fin.ext h14
    rw [he]
    exact blockRow2B0_14
  by_cases h15:i.val=15
  · have he : i=15 := Fin.ext h15
    rw [he]
    exact blockRow2B0_15
  by_cases h16:i.val=16
  · have he : i=16 := Fin.ext h16
    rw [he]
    exact blockRow2B0_16
  by_cases h17:i.val=17
  · have he : i=17 := Fin.ext h17
    rw [he]
    exact blockRow2B0_17
  by_cases h18:i.val=18
  · have he : i=18 := Fin.ext h18
    rw [he]
    exact blockRow2B0_18
  by_cases h19:i.val=19
  · have he : i=19 := Fin.ext h19
    rw [he]
    exact blockRow2B0_19
  by_cases h20:i.val=20
  · have he : i=20 := Fin.ext h20
    rw [he]
    exact blockRow2B0_20
  by_cases h21:i.val=21
  · have he : i=21 := Fin.ext h21
    rw [he]
    exact blockRow2B0_21
  by_cases h22:i.val=22
  · have he : i=22 := Fin.ext h22
    rw [he]
    exact blockRow2B0_22
  by_cases h23:i.val=23
  · have he : i=23 := Fin.ext h23
    rw [he]
    exact blockRow2B0_23
  by_cases h24:i.val=24
  · have he : i=24 := Fin.ext h24
    rw [he]
    exact blockRow2B0_24
  by_cases h25:i.val=25
  · have he : i=25 := Fin.ext h25
    rw [he]
    exact blockRow2B0_25
  by_cases h26:i.val=26
  · have he : i=26 := Fin.ext h26
    rw [he]
    exact blockRow2B0_26
  by_cases h27:i.val=27
  · have he : i=27 := Fin.ext h27
    rw [he]
    exact blockRow2B0_27
  by_cases h28:i.val=28
  · have he : i=28 := Fin.ext h28
    rw [he]
    exact blockRow2B0_28
  have he : i=29 := Fin.ext (by omega)
  rw [he]
  exact blockRow2B0_29

theorem blockPSD2B0 : Matrix.PosSemidef (fun i j=>(orbitIntBlock orbitIdxA signFlip5 orbitSign2 0 i j:ℂ)) := by
  simpa only [blockQuot2_actual,blockMat2B0] using blockCert2B0
#print axioms blockPSD2B0
end Pancake
