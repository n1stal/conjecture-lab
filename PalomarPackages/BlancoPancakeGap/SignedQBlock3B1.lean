module

public import SignedOrbitVal3
public import SignedOrbitRow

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

def blockD3B1:ℤ := 142816844602392403542324978595654793008351409208695992830465633498605723997116042042873916618940216386000
def blockW3B1:Array ℤ := #[23802807433732067257054163099275798834725234868115998805077605583100953999519340340478986103156702731000,23802807433732067257054163099275798834725234868115998805077605583100953999519340340478986103156702731000,23802807433732067257054163099275798834725234868115998805077605583100953999519340340478986103156702731000,35704211150598100885581244648913698252087852302173998207616408374651430999279010510718479154735054096500,28563368920478480708464995719130958601670281841739198566093126699721144799423208408574783323788043277200,28563368920478480708464995719130958601670281841739198566093126699721144799423208408574783323788043277200,23802807433732067257054163099275798834725234868115998805077605583100953999519340340478986103156702731000,23802807433732067257054163099275798834725234868115998805077605583100953999519340340478986103156702731000,1190140371686603362852708154963789941736261743405799940253880279155047699975967017023949305157835136550,35704211150598100885581244648913698252087852302173998207616408374651430999279010510718479154735054096500,23802807433732067257054163099275798834725234868115998805077605583100953999519340340478986103156702731000,1190140371686603362852708154963789941736261743405799940253880279155047699975967017023949305157835136550,216389158488473338700492391811598171224774862437418170955250959846372309086539457640718055483242752100,53609926652549701029401268241612159537669447901162159470895508070047193692611126892970689421524105250,53609926652549701029401268241612159537669447901162159470895508070047193692611126892970689421524105250,69623281366947663674547101612483324074895386884626181131033127363697654146248216744117778469511825,216389158488473338700492391811598171224774862437418170955250959846372309086539457640718055483242752100,69623281366947663674547101612483324074895386884626181131033127363697654146248216744117778469511825,4844533398995671761951322204737272490106899905315332185565319996560574084027002783001150495893494450,27098320435895234134706011986147327202800261138386368570781505231881177013975313726138248843,21420281858038707536888414909629476131485502457610041831940039856325823530811281511857,236546265595892578451461305316721814753075466538065510845819006891335502417685645920,30710650197966803028452684423935708025877019883807878069462366692325475628742835760,2703041835260340425945870309284428893864447660699432520479165953009020946389850440,1686420585331573038669247913112655876884189306166297868534220505173707268024647760,12084989924963657589751171477551116966684482561984897791943438843062503097920418000,6624860208136818710666688186530822054592960621864700508145805462637557656875294271840,233351455434896066107999490244737241422509918699421453779865142847186919710523233440,18011180695879190945851910058643689415906998049098991343507293165774641292160952000,192593962472922811507864123542482453622318484647316729105991261044957906635640739228973991566691374840000]
def blockG3B1:Array (Array ℤ) := #[
  #[6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,-1,0,0,0,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,-1,0,0,0,0,0,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[-1,0,0,-1,0,0,0,0,0,0,0,0,55,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,-1,0,-1,0,-1,0,0,0,0,111,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,-1,0,0,0,0,-1,-1,0,0,111,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,-1,0,0,0,0,0,0,-5,0,0,0,0,-1,0,3080,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,-1,0,-1,0,0,0,0,0,0,55,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,-1,0,0,0,0,0,0,0,0,-5,0,0,-1,0,0,3080,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,1,0,0,0,0,1,0,0,0,0,0,-12,4,0,112,0,0,268,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,-666,2,111,4,4256575,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,-1,0,0,0,0,5,0,0,0,-3,-23,0,133,0,0,-3,53970,2966607155,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,-5,1,0,0,0,-1,-24,-139,3,-6,1,-66900,470842975,37003312895,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,1,0,0,1,0,0,-24,4,-6,2,1,4,-217015,-458908560,767679495,125675266305,0,0,0,0,0,0,0],
  #[0,0,0,0,-1,0,0,0,-1,0,0,5,0,-5,1,-29,-12,139,1,23885,530315,304857730,-364068220,420413692330,0,0,0,0,0,0],
  #[-1,0,0,0,-1,0,0,0,-1,0,0,0,-2,-5,0,637,0,0,-117,275730,-149735305,288215235,-985234470,-25914702825,402871626965,0,0,0,0,0],
  #[0,0,0,0,0,-1,-1,0,0,0,0,-1,0,-4,-5,-1,12,-29,19,-46675,-72049925,-17905444360,-1908380860,33257852575,19652099430,146668369089,0,0,0,0],
  #[0,-1,0,0,0,0,0,0,0,-1,0,0,0,0,0,-111,-3,666,19,-81180,22388855,4157512745,-45309455,-13023197635,22333392330,14300209451,8407411045,0,0,0],
  #[0,0,1,0,0,0,0,0,0,0,1,0,-12,0,4,0,0,112,-24,-209832,-123249168,705158521,-6937779821,-1032452362,-26426688824,3723887782,-67766224,29118341153,0,0],
  #[0,0,0,-1,0,0,0,0,0,0,0,5,-3,0,-23,0,0,133,-6,-7903,-593705622,-2688737716,-92030439,-26024221668,-12049874846,-5063224706,-41125996,-908977503,99023421109,0],
  #[-1,0,0,0,0,-1,0,0,0,0,0,-1,-2,0,-5,0,0,637,-4,-42007,-20379618,-687573299,202834994,134413093,-39187874459,-17567216772,-431945829,-1594983122,-5915411669,1]]
def blockMat3B1 (i j:Fin 30):ℤ := quotientBlock quotNextB quotVal3 1 i j
def blockCheck3B1 (i:Fin 30):Prop :=
  intGramRow blockW3B1 blockG3B1 i.val=quotientRow quotNextB quotVal3 blockD3B1 1 i
instance blockDec3B1 (i:Fin 30):Decidable (blockCheck3B1 i) :=
  inferInstanceAs (Decidable (intGramRow blockW3B1 blockG3B1 i.val=quotientRow quotNextB quotVal3 blockD3B1 1 i))
theorem blockRow3B1_0:blockCheck3B1 0 := by decide +kernel
theorem blockRow3B1_1:blockCheck3B1 1 := by decide +kernel
theorem blockRow3B1_2:blockCheck3B1 2 := by decide +kernel
theorem blockRow3B1_3:blockCheck3B1 3 := by decide +kernel
theorem blockRow3B1_4:blockCheck3B1 4 := by decide +kernel
theorem blockRow3B1_5:blockCheck3B1 5 := by decide +kernel
theorem blockRow3B1_6:blockCheck3B1 6 := by decide +kernel
theorem blockRow3B1_7:blockCheck3B1 7 := by decide +kernel
theorem blockRow3B1_8:blockCheck3B1 8 := by decide +kernel
theorem blockRow3B1_9:blockCheck3B1 9 := by decide +kernel
theorem blockRow3B1_10:blockCheck3B1 10 := by decide +kernel
theorem blockRow3B1_11:blockCheck3B1 11 := by decide +kernel
theorem blockRow3B1_12:blockCheck3B1 12 := by decide +kernel
theorem blockRow3B1_13:blockCheck3B1 13 := by decide +kernel
theorem blockRow3B1_14:blockCheck3B1 14 := by decide +kernel
theorem blockRow3B1_15:blockCheck3B1 15 := by decide +kernel
theorem blockRow3B1_16:blockCheck3B1 16 := by decide +kernel
theorem blockRow3B1_17:blockCheck3B1 17 := by decide +kernel
theorem blockRow3B1_18:blockCheck3B1 18 := by decide +kernel
theorem blockRow3B1_19:blockCheck3B1 19 := by decide +kernel
theorem blockRow3B1_20:blockCheck3B1 20 := by decide +kernel
theorem blockRow3B1_21:blockCheck3B1 21 := by decide +kernel
theorem blockRow3B1_22:blockCheck3B1 22 := by decide +kernel
theorem blockRow3B1_23:blockCheck3B1 23 := by decide +kernel
theorem blockRow3B1_24:blockCheck3B1 24 := by decide +kernel
theorem blockRow3B1_25:blockCheck3B1 25 := by decide +kernel
theorem blockRow3B1_26:blockCheck3B1 26 := by decide +kernel
theorem blockRow3B1_27:blockCheck3B1 27 := by decide +kernel
theorem blockRow3B1_28:blockCheck3B1 28 := by decide +kernel
theorem blockRow3B1_29:blockCheck3B1 29 := by decide +kernel

theorem blockCert3B1 : Matrix.PosSemidef (fun i j=>(blockMat3B1 i j:ℂ)) := by
  apply intGram_row_certificate (K:=30) blockMat3B1 blockD3B1 (by decide) blockW3B1 blockG3B1
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro i
  change intGramRow blockW3B1 blockG3B1 i.val = List.ofFn (fun j:Fin 30=>blockD3B1*quotientBlock quotNextB quotVal3 1 i j)
  rw [←quotientRow_eq]
  by_cases h0:i.val=0
  · have he : i=0 := Fin.ext h0
    rw [he]
    exact blockRow3B1_0
  by_cases h1:i.val=1
  · have he : i=1 := Fin.ext h1
    rw [he]
    exact blockRow3B1_1
  by_cases h2:i.val=2
  · have he : i=2 := Fin.ext h2
    rw [he]
    exact blockRow3B1_2
  by_cases h3:i.val=3
  · have he : i=3 := Fin.ext h3
    rw [he]
    exact blockRow3B1_3
  by_cases h4:i.val=4
  · have he : i=4 := Fin.ext h4
    rw [he]
    exact blockRow3B1_4
  by_cases h5:i.val=5
  · have he : i=5 := Fin.ext h5
    rw [he]
    exact blockRow3B1_5
  by_cases h6:i.val=6
  · have he : i=6 := Fin.ext h6
    rw [he]
    exact blockRow3B1_6
  by_cases h7:i.val=7
  · have he : i=7 := Fin.ext h7
    rw [he]
    exact blockRow3B1_7
  by_cases h8:i.val=8
  · have he : i=8 := Fin.ext h8
    rw [he]
    exact blockRow3B1_8
  by_cases h9:i.val=9
  · have he : i=9 := Fin.ext h9
    rw [he]
    exact blockRow3B1_9
  by_cases h10:i.val=10
  · have he : i=10 := Fin.ext h10
    rw [he]
    exact blockRow3B1_10
  by_cases h11:i.val=11
  · have he : i=11 := Fin.ext h11
    rw [he]
    exact blockRow3B1_11
  by_cases h12:i.val=12
  · have he : i=12 := Fin.ext h12
    rw [he]
    exact blockRow3B1_12
  by_cases h13:i.val=13
  · have he : i=13 := Fin.ext h13
    rw [he]
    exact blockRow3B1_13
  by_cases h14:i.val=14
  · have he : i=14 := Fin.ext h14
    rw [he]
    exact blockRow3B1_14
  by_cases h15:i.val=15
  · have he : i=15 := Fin.ext h15
    rw [he]
    exact blockRow3B1_15
  by_cases h16:i.val=16
  · have he : i=16 := Fin.ext h16
    rw [he]
    exact blockRow3B1_16
  by_cases h17:i.val=17
  · have he : i=17 := Fin.ext h17
    rw [he]
    exact blockRow3B1_17
  by_cases h18:i.val=18
  · have he : i=18 := Fin.ext h18
    rw [he]
    exact blockRow3B1_18
  by_cases h19:i.val=19
  · have he : i=19 := Fin.ext h19
    rw [he]
    exact blockRow3B1_19
  by_cases h20:i.val=20
  · have he : i=20 := Fin.ext h20
    rw [he]
    exact blockRow3B1_20
  by_cases h21:i.val=21
  · have he : i=21 := Fin.ext h21
    rw [he]
    exact blockRow3B1_21
  by_cases h22:i.val=22
  · have he : i=22 := Fin.ext h22
    rw [he]
    exact blockRow3B1_22
  by_cases h23:i.val=23
  · have he : i=23 := Fin.ext h23
    rw [he]
    exact blockRow3B1_23
  by_cases h24:i.val=24
  · have he : i=24 := Fin.ext h24
    rw [he]
    exact blockRow3B1_24
  by_cases h25:i.val=25
  · have he : i=25 := Fin.ext h25
    rw [he]
    exact blockRow3B1_25
  by_cases h26:i.val=26
  · have he : i=26 := Fin.ext h26
    rw [he]
    exact blockRow3B1_26
  by_cases h27:i.val=27
  · have he : i=27 := Fin.ext h27
    rw [he]
    exact blockRow3B1_27
  by_cases h28:i.val=28
  · have he : i=28 := Fin.ext h28
    rw [he]
    exact blockRow3B1_28
  have he : i=29 := Fin.ext (by omega)
  rw [he]
  exact blockRow3B1_29

theorem blockPSD3B1 : Matrix.PosSemidef (fun i j=>(orbitIntBlock orbitIdxB signFlip5 orbitSign3 1 i j:ℂ)) := by
  simpa only [blockQuot3_actual,blockMat3B1] using blockCert3B1
#print axioms blockPSD3B1
end Pancake
