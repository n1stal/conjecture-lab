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

def blockD3B0:ℤ := 71736176656733698823488164163183777778178290522911450488649407804779680115606981358651122170921666067744724881701470720
def blockW3B0:Array ℤ := #[17934044164183424705872041040795944444544572630727862622162351951194920028901745339662780542730416516936181220425367680,17934044164183424705872041040795944444544572630727862622162351951194920028901745339662780542730416516936181220425367680,17934044164183424705872041040795944444544572630727862622162351951194920028901745339662780542730416516936181220425367680,11956029442788949803914694027197296296363048420485241748108234634129946685934496893108520361820277677957454146950245120,14347235331346739764697632832636755555635658104582290097729881560955936023121396271730224434184333213548944976340294144,14347235331346739764697632832636755555635658104582290097729881560955936023121396271730224434184333213548944976340294144,17934044164183424705872041040795944444544572630727862622162351951194920028901745339662780542730416516936181220425367680,17934044164183424705872041040795944444544572630727862622162351951194920028901745339662780542730416516936181220425367680,597801472139447490195734701359864814818152421024262087405411731706497334296724844655426018091013883897872707347512256,11956029442788949803914694027197296296363048420485241748108234634129946685934496893108520361820277677957454146950245120,17934044164183424705872041040795944444544572630727862622162351951194920028901745339662780542730416516936181220425367680,597801472139447490195734701359864814818152421024262087405411731706497334296724844655426018091013883897872707347512256,108691176752626816399224491156339057239664076549865834073711223946635878963040880846441094198366160708704128608638592,27422085877956306889712600979810312606337267019461563642450079436077859371409396543826881563807976325590491162729920,27422085877956306889712600979810312606337267019461563642450079436077859371409396543826881563807976325590491162729920,83097229933200929968826063575182765473749293998368374674091149806296543549725444072202671405478716138153003523424,108691176752626816399224491156339057239664076549865834073711223946635878963040880846441094198366160708704128608638592,83097229933200929968826063575182765473749293998368374674091149806296543549725444072202671405478716138153003523424,2029486458148980812592883918820282643208306754609489769096109193118154435787603272209296702486484440748079180832,45895115475413380766507226766605298111587289250168080117420574475857762948543583525140089640384199988256,22541543919395339346635761264437992833726544476636254188367477599238477322976696779189798238441775360,23358824445868118857078870693979691659884724824309376589985881672282286530288001126949078983392480,1984517768368264991132318235945033344657011236048833846190836025580059746059808088017456503471383,187203929893262019953115827139553993838584385081139689251827027061164612425947938190552876461585,7825433618756549901473781768117127767106070054332809089789709305766852772654263571809178518720,9990483964338312427531608417291017284115654148313889791521641863684917944126476816334336312320,6965660188684498402130854160473224723084731185002611843172563136095300192106532414509166115840,7380608676716287378349258593879193597853288996953725883029407749989262743098950535927245214720,80048464953004427367852549764123229778069272830030051362329180336322857242086041895391913953280,83025090655845703063609197232946160016764455044308597865011835145645332987726549968242934237949164473938864047326822400]
def blockG3B0:Array (Array ℤ) := #[
  #[4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,1,0,0,0,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,1,0,0,0,0,0,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[1,0,0,-1,0,0,0,0,0,0,0,0,55,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,-1,0,1,0,1,0,0,0,0,109,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,-1,0,0,0,0,1,1,0,0,109,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,1,0,0,0,0,0,0,-5,0,0,0,0,1,0,1980,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,1,0,-1,0,0,0,0,0,0,55,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,1,0,0,0,0,0,0,0,0,-5,0,0,1,0,0,1980,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,-1,0,0,0,0,1,0,0,0,0,0,12,-6,0,110,0,0,8926,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,-1,0,0,0,0,1,0,0,0,0,0,0,0,436,-3,109,-220,44220097,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,1,0,0,0,0,5,0,0,0,2,-25,0,95,0,0,-419,-1788120,3271238403,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,5,1,0,0,0,-1,-24,91,2,4,-55,-1333148,-223832611,85345841008,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,-1,0,0,1,0,0,24,-6,-4,3,1,220,9434089,236593662,-1062090084,338837024384,0,0,0,0,0,0,0],
  #[0,0,0,0,1,0,0,0,-1,0,0,5,0,5,-1,-19,-12,91,55,-1982861,87481839,2766991116,1308529084,1130921356948,0,0,0,0,0,0],
  #[1,0,0,0,-1,0,0,0,1,0,0,0,-3,-5,0,455,0,0,3901,-7264440,-89985614,-3526232875,7789554965,73862153927,4052914231231,0,0,0,0,0],
  #[0,0,0,0,0,-1,1,0,0,0,0,1,0,-6,-5,1,12,19,-1045,1595467,-66164580,-39209234019,-2427197675,76229783239,112385656371,3543351869007,0,0,0,0],
  #[0,1,0,0,0,0,0,0,0,-1,0,0,0,0,0,-109,-2,436,1045,-91436,23618362,6671586461,285908049,-31557546405,-99420373545,306131084615,5812883996513,0,0,0],
  #[0,0,-1,0,0,0,0,0,0,0,1,0,12,0,-6,0,0,110,-864,-9517750,-55932294,-2481134238,-21098003930,-6804474782,242225022402,-132915599566,-29876795680,3344139505229,0,0],
  #[0,0,0,1,0,0,0,0,0,0,0,5,2,0,-25,0,0,95,-144,-455665,-170204098,-8721779474,-4711685590,-73036467442,52319807214,-398510712964,-21187038490,-392392961651,1071916171949,0],
  #[1,0,0,0,0,-1,0,0,0,0,0,1,-3,0,-5,0,0,455,216,-1983145,9127831,-1752156163,-283158355,-31530236849,-661152268445,-460645499340,-394528951215,-46145286426,-138053270189,1]]
def blockMat3B0 (i j:Fin 30):ℤ := quotientBlock quotNextB quotVal3 0 i j
def blockCheck3B0 (i:Fin 30):Prop :=
  intGramRow blockW3B0 blockG3B0 i.val=quotientRow quotNextB quotVal3 blockD3B0 0 i
instance blockDec3B0 (i:Fin 30):Decidable (blockCheck3B0 i) :=
  inferInstanceAs (Decidable (intGramRow blockW3B0 blockG3B0 i.val=quotientRow quotNextB quotVal3 blockD3B0 0 i))
theorem blockRow3B0_0:blockCheck3B0 0 := by decide +kernel
theorem blockRow3B0_1:blockCheck3B0 1 := by decide +kernel
theorem blockRow3B0_2:blockCheck3B0 2 := by decide +kernel
theorem blockRow3B0_3:blockCheck3B0 3 := by decide +kernel
theorem blockRow3B0_4:blockCheck3B0 4 := by decide +kernel
theorem blockRow3B0_5:blockCheck3B0 5 := by decide +kernel
theorem blockRow3B0_6:blockCheck3B0 6 := by decide +kernel
theorem blockRow3B0_7:blockCheck3B0 7 := by decide +kernel
theorem blockRow3B0_8:blockCheck3B0 8 := by decide +kernel
theorem blockRow3B0_9:blockCheck3B0 9 := by decide +kernel
theorem blockRow3B0_10:blockCheck3B0 10 := by decide +kernel
theorem blockRow3B0_11:blockCheck3B0 11 := by decide +kernel
theorem blockRow3B0_12:blockCheck3B0 12 := by decide +kernel
theorem blockRow3B0_13:blockCheck3B0 13 := by decide +kernel
theorem blockRow3B0_14:blockCheck3B0 14 := by decide +kernel
theorem blockRow3B0_15:blockCheck3B0 15 := by decide +kernel
theorem blockRow3B0_16:blockCheck3B0 16 := by decide +kernel
theorem blockRow3B0_17:blockCheck3B0 17 := by decide +kernel
theorem blockRow3B0_18:blockCheck3B0 18 := by decide +kernel
theorem blockRow3B0_19:blockCheck3B0 19 := by decide +kernel
theorem blockRow3B0_20:blockCheck3B0 20 := by decide +kernel
theorem blockRow3B0_21:blockCheck3B0 21 := by decide +kernel
theorem blockRow3B0_22:blockCheck3B0 22 := by decide +kernel
theorem blockRow3B0_23:blockCheck3B0 23 := by decide +kernel
theorem blockRow3B0_24:blockCheck3B0 24 := by decide +kernel
theorem blockRow3B0_25:blockCheck3B0 25 := by decide +kernel
theorem blockRow3B0_26:blockCheck3B0 26 := by decide +kernel
theorem blockRow3B0_27:blockCheck3B0 27 := by decide +kernel
theorem blockRow3B0_28:blockCheck3B0 28 := by decide +kernel
theorem blockRow3B0_29:blockCheck3B0 29 := by decide +kernel

theorem blockCert3B0 : Matrix.PosSemidef (fun i j=>(blockMat3B0 i j:ℂ)) := by
  apply intGram_row_certificate (K:=30) blockMat3B0 blockD3B0 (by decide) blockW3B0 blockG3B0
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro i
  change intGramRow blockW3B0 blockG3B0 i.val = List.ofFn (fun j:Fin 30=>blockD3B0*quotientBlock quotNextB quotVal3 0 i j)
  rw [←quotientRow_eq]
  by_cases h0:i.val=0
  · have he : i=0 := Fin.ext h0
    rw [he]
    exact blockRow3B0_0
  by_cases h1:i.val=1
  · have he : i=1 := Fin.ext h1
    rw [he]
    exact blockRow3B0_1
  by_cases h2:i.val=2
  · have he : i=2 := Fin.ext h2
    rw [he]
    exact blockRow3B0_2
  by_cases h3:i.val=3
  · have he : i=3 := Fin.ext h3
    rw [he]
    exact blockRow3B0_3
  by_cases h4:i.val=4
  · have he : i=4 := Fin.ext h4
    rw [he]
    exact blockRow3B0_4
  by_cases h5:i.val=5
  · have he : i=5 := Fin.ext h5
    rw [he]
    exact blockRow3B0_5
  by_cases h6:i.val=6
  · have he : i=6 := Fin.ext h6
    rw [he]
    exact blockRow3B0_6
  by_cases h7:i.val=7
  · have he : i=7 := Fin.ext h7
    rw [he]
    exact blockRow3B0_7
  by_cases h8:i.val=8
  · have he : i=8 := Fin.ext h8
    rw [he]
    exact blockRow3B0_8
  by_cases h9:i.val=9
  · have he : i=9 := Fin.ext h9
    rw [he]
    exact blockRow3B0_9
  by_cases h10:i.val=10
  · have he : i=10 := Fin.ext h10
    rw [he]
    exact blockRow3B0_10
  by_cases h11:i.val=11
  · have he : i=11 := Fin.ext h11
    rw [he]
    exact blockRow3B0_11
  by_cases h12:i.val=12
  · have he : i=12 := Fin.ext h12
    rw [he]
    exact blockRow3B0_12
  by_cases h13:i.val=13
  · have he : i=13 := Fin.ext h13
    rw [he]
    exact blockRow3B0_13
  by_cases h14:i.val=14
  · have he : i=14 := Fin.ext h14
    rw [he]
    exact blockRow3B0_14
  by_cases h15:i.val=15
  · have he : i=15 := Fin.ext h15
    rw [he]
    exact blockRow3B0_15
  by_cases h16:i.val=16
  · have he : i=16 := Fin.ext h16
    rw [he]
    exact blockRow3B0_16
  by_cases h17:i.val=17
  · have he : i=17 := Fin.ext h17
    rw [he]
    exact blockRow3B0_17
  by_cases h18:i.val=18
  · have he : i=18 := Fin.ext h18
    rw [he]
    exact blockRow3B0_18
  by_cases h19:i.val=19
  · have he : i=19 := Fin.ext h19
    rw [he]
    exact blockRow3B0_19
  by_cases h20:i.val=20
  · have he : i=20 := Fin.ext h20
    rw [he]
    exact blockRow3B0_20
  by_cases h21:i.val=21
  · have he : i=21 := Fin.ext h21
    rw [he]
    exact blockRow3B0_21
  by_cases h22:i.val=22
  · have he : i=22 := Fin.ext h22
    rw [he]
    exact blockRow3B0_22
  by_cases h23:i.val=23
  · have he : i=23 := Fin.ext h23
    rw [he]
    exact blockRow3B0_23
  by_cases h24:i.val=24
  · have he : i=24 := Fin.ext h24
    rw [he]
    exact blockRow3B0_24
  by_cases h25:i.val=25
  · have he : i=25 := Fin.ext h25
    rw [he]
    exact blockRow3B0_25
  by_cases h26:i.val=26
  · have he : i=26 := Fin.ext h26
    rw [he]
    exact blockRow3B0_26
  by_cases h27:i.val=27
  · have he : i=27 := Fin.ext h27
    rw [he]
    exact blockRow3B0_27
  by_cases h28:i.val=28
  · have he : i=28 := Fin.ext h28
    rw [he]
    exact blockRow3B0_28
  have he : i=29 := Fin.ext (by omega)
  rw [he]
  exact blockRow3B0_29

theorem blockPSD3B0 : Matrix.PosSemidef (fun i j=>(orbitIntBlock orbitIdxB signFlip5 orbitSign3 0 i j:ℂ)) := by
  simpa only [blockQuot3_actual,blockMat3B0] using blockCert3B0
#print axioms blockPSD3B0
end Pancake
