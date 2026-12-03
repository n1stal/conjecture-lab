module

public import EBMagic.Walsh
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section


namespace EBMagic
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

def index : G ≃ Fin 128 := (Equiv.piCongrRight (fun _ : Fin 7 => (ZMod.finEquiv 2).toEquiv.symm)).trans finFunctionFinEquiv

def integerSeed : List ℤ := [
 -10,-5,-9,-8,-9,-10,-10,9, -7,10,9,-8,8,10,-8,-10,
 8,7,-10,8,-11,-7,6,8, -11,6,9,-8,-11,-10,-9,-10,
 6,8,-10,10,-10,-7,-9,-9, 9,-8,-8,-6,6,11,8,10,
 10,-10,-11,-12,10,11,-7,-10, -10,11,-8,9,10,8,-7,9,
 8,9,-6,8,-11,-9,10,-7, 9,-9,10,3,8,-9,-9,8,
 10,-9,-6,8,9,9,-12,-8, 11,-11,10,-10,-10,9,6,7,
 9,8,8,9,9,-8,-10,7, 10,-10,8,12,3,-9,8,5,
 -9,2,-9,10,-9,11,-10,-9, -9,-7,-8,6,-6,10,-7,-10]

def uZ (x:G):ℤ := integerSeed[index x |>.val]!
def hZ (z:G):ℤ := ∑ x:G,chZ z x * uZ x

lemma normZ : (∑ x:G,uZ x*uZ x)=10028:=by decide +kernel
lemma quarticZ : (∑ x:G,(uZ x)^4)=887384:=by decide +kernel
-- Direct exact integer Walsh values; no oracle/native_decide.
def expectedWalsh : List ℤ := [
 -48,-94,92,130,100,54,-40,78,-94,-104,90,108,130,-112,106,116,
 98,124,-102,104,86,-32,110,-116,-112,-122,-100,-98,120,-58,92,-90,
 -66,96,-90,-92,78,80,102,-92,48,-82,-100,110,-124,-102,104,130,
 -124,-122,104,-74,-92,-74,-128,-50,-102,112,-86,-108,-106,100,118,88,
 -110,-92,118,-92,-98,-56,98,-120,-80,94,-120,106,-24,118,104,90,
 -128,-102,96,-106,-116,94,-108,114,-110,-96,-82,96,98,-64,-98,-96,
 -108,-98,-124,-110,100,-74,-36,-126,114,-96,-114,104,-122,100,114,-100,
 102,96,82,64,-122,104,-110,-120,-112,102,80,114,-100,114,-108,-90]
lemma hZ_replay (i:Fin 128) : hZ (index.symm i)=expectedWalsh[i.val]! := by
  fin_cases i <;> decide +kernel
lemma quarticWalshZ : (∑ z:G,(hZ z)^4)=14593487872:=by
  calc
    _ = ∑ i:Fin 128,(hZ (index.symm i))^4 := (Equiv.sum_comp index.symm _).symm
    _ = ∑ i:Fin 128,(expectedWalsh[i.val]!)^4 := by simp_rw[hZ_replay]
    _ = _ := by decide +kernel

noncomputable def u (x:G):ℝ := uZ x
noncomputable def H (z:G):ℝ := walsh u z
lemma H_eq (z:G):H z=(hZ z:ℝ):=by
  unfold H walsh hZ u ch
  push_cast
  rfl
lemma S_exact : (∑ x:G,u x*u x)=(10028:ℝ):=by unfold u; exact_mod_cast normZ
lemma U4_exact : (∑ x:G,(u x)^4)=(887384:ℝ):=by unfold u; exact_mod_cast quarticZ
lemma H4_exact : (∑ z:G,(H z)^4)=(14593487872:ℝ):=by
  simp_rw[H_eq];exact_mod_cast quarticWalshZ
noncomputable def S:ℝ:=10028
noncomputable def U4:ℝ:=887384
noncomputable def H4:ℝ:=14593487872
lemma S_pos:0<S:=by norm_num[S]
noncomputable def R:ℝ:=(128-24)*(128^2*U4+H4)+2*128^2*S*S
noncomputable def T:ℝ:=16*(128^2*U4+H4-24*128*S*S)
lemma R_val:R=6324944052224:=by norm_num[R,S,U4,H4]
lemma T_val:T=-4476645457920:=by norm_num[T,S,U4,H4]
lemma R_pos:0<R:=by rw[R_val];norm_num
lemma T_neg:T<0:=by rw[T_val];norm_num
lemma square_gap:2*T*T-R*R=75791848067779342106624:=by rw[R_val,T_val];norm_num
#print axioms normZ
#print axioms quarticWalshZ
#print axioms S_exact
#print axioms U4_exact
#print axioms H4_exact
#print axioms square_gap
end EBMagic
