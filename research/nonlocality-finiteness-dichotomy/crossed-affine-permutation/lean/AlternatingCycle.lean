module
public import ResidualGray
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Field.ZMod
@[expose] public section
noncomputable section

namespace OptimalModPR
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def color (x:Bool):ℕ := if x then 1 else 0

/-- The alternating matching on a consecutive path, with colours of
edges inherited from the ORIGINAL absolute lower endpoint parity.
This is an involution, fixing an unmatched boundary vertex. -/
def mate (size start:ℕ)(x:Bool)(i:ℕ):ℕ :=
  if (start+i)%2=color x then
    if i+1 < size then i+1 else i
  else if 0 < i then i-1 else i

theorem mate_lt {size start i:ℕ}(hi:i < size)(x:Bool):
    mate size start x i < size := by
  unfold mate
  split_ifs <;> omega

theorem mate_involutive {size start i:ℕ}(hi:i < size)(x:Bool):
    mate size start x (mate size start x i)=i := by
  cases x <;> unfold mate color <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    split_ifs <;> omega

def mateFin (d start:ℕ)(x:Bool)(i:Fin d):Fin d :=
  ⟨mate d start x i.val,mate_lt i.isLt x⟩

theorem mateFin_involutive (d start:ℕ)(x:Bool):
    Function.Involutive (mateFin d start x) := by
  intro i
  apply Fin.ext
  exact mate_involutive i.isLt x

def mateEquiv (d start:ℕ)(x:Bool):Fin d≃Fin d where
  toFun:=mateFin d start x
  invFun:=mateFin d start x
  left_inv:=mateFin_involutive d start x
  right_inv:=mateFin_involutive d start x

/-- Position of one lifted prefix and lower endpoint of a lifted
old edge. Reflection of the second half preserves edge colour. -/
def upIndex (r i:ℕ)(b:Bool):ℕ := if b then 2*r-1-i else i
def upEdge (r i:ℕ)(b:Bool):ℕ := if b then 2*r-2-i else i

theorem up_index_lt {r i:ℕ}(hi:i < r)(b:Bool):
    upIndex r i b < 2*r := by cases b <;> simp [upIndex] <;> omega

theorem up_edge_properties {r i:ℕ}(hi:i+1 < r)(b:Bool):
    upEdge r i b+1 < 2*r ∧ upEdge r i b%2=i%2 ∧
    ((upIndex r i b=upEdge r i b ∧
      upIndex r (i+1) b=upEdge r i b+1) ∨
     (upIndex r i b=upEdge r i b+1 ∧
      upIndex r (i+1) b=upEdge r i b)) := by
  cases b <;> simp [upEdge,upIndex] <;> omega

/-- If an unmatched old vertex does not acquire the new middle join
edge of its chosen colour, its lift remains unmatched. -/
theorem unmatched_lift {r i:ℕ}(hi:i < r)(x b:Bool)
    (hm:mate r 0 x i=i)
    (hnot:¬(i+1=r ∧ i%2=color x)):
    mate (2*r) 0 x (upIndex r i b)=upIndex r i b := by
  cases x <;> cases b <;>
    simp only [mate,color,upIndex,Bool.false_eq_true,ite_false,ite_true,zero_add] at * <;>
    split_ifs at * <;> omega

/-- The new middle join precisely matches the two copies of the last
old vertex, before its fresh bit is queried. -/
theorem join_edge {r i:ℕ}(hi:i < r)(x:Bool)
    (hjoin:i+1=r)(hcol:i%2=color x):
    mate (2*r) 0 x i=i+1 ∧ mate (2*r) 0 x (i+1)=i ∧
    upIndex r i false=i ∧ upIndex r i true=i+1 := by
  cases x <;> simp [mate,color,upIndex] at * <;> split_ifs <;> omega

theorem mate_edge {r i start:ℕ}(hi:i+1 < r)(x:Bool)
    (hc:(start+i)%2=color x):
    mate r start x i=i+1 ∧ mate r start x (i+1)=i := by
  cases x <;> simp only [mate,color,Bool.false_eq_true,ite_false,ite_true] at * <;>
    split_ifs <;> omega

/-- Absolute mate in the accepted suffix, after deleting the residual
prefix. Edges whose other endpoint was removed are cut, not matched. -/
def suffixMate (total cut:ℕ)(x:Bool)(i:ℕ):ℕ :=
  cut+mate (total-cut) cut x (i-cut)

theorem suffix_mate_formula {total cut i:ℕ}(hi:i < total)(hc:cut ≤ i)
    (x:Bool):
    suffixMate total cut x i=
      if cut ≤ mate total 0 x i then mate total 0 x i else i := by
  cases x <;> simp only [suffixMate,mate,color,Bool.false_eq_true,ite_false,ite_true,zero_add] <;>
    split_ifs <;> omega

/-- When an edge is cut by the accepted suffix, the remaining lower
endpoint is unmatched in the retained residual prefix. -/
theorem residual_cut_unmatched {total cut i:ℕ}(hi:i+1 < total)
    (hc:cut=i+1)(x:Bool)(hcol:i%2=color x):
    mate cut 0 x i=i := by
  simp [mate,hcol,hc]

/-- An unmatched vertex surviving in the residual prefix stays unmatched. -/
theorem residual_unmatched {total cut i:ℕ}(hi:i < cut)(hc:cut ≤ total)
    (x:Bool)(hm:mate total 0 x i=i):mate cut 0 x i=i := by
  cases x <;> simp only [mate,color,Bool.false_eq_true,ite_false,ite_true,zero_add] at * <;>
    split_ifs at * <;> omega

/-- Position labels along the base cycle t0∘t1 in the path of d vertices.
The forward odd positions are labelled 1,2,... and the returning even
positions in reverse order. -/
def baseLabel (d i:ℕ):ℕ :=
  if i=0 then 0 else if i%2=1 then (i+1)/2 else d-i/2

theorem baseLabel_lt {d i:ℕ}(hd:0 < d)(hi:i < d):baseLabel d i < d := by
  unfold baseLabel
  split_ifs <;> omega

theorem baseLabel_injective {d i j:ℕ}(hi:i < d)(hj:j < d)
    (he:baseLabel d i=baseLabel d j):i=j := by
  unfold baseLabel at he
  split_ifs at he <;> omega

/-- Exact cyclic increment relation, before reduction modulo d.
This is purely symbolic arithmetic for every positive d. -/
theorem base_cycle_nat {d i:ℕ}(hd:2 ≤ d)(hi:i < d):
    let j:=mate d 0 false (mate d 0 true i)
    baseLabel d j=baseLabel d i+1 ∨
      (baseLabel d j=0 ∧ baseLabel d i+1=d) := by
  dsimp only
  unfold mate baseLabel color
  simp only [Bool.false_eq_true,ite_false,ite_true,zero_add]
  split_ifs <;> (first | contradiction | omega)

theorem base_cycle_mod {d:ℕ}[NeZero d](hd:2 ≤ d){i:ℕ}(hi:i < d):
    (baseLabel d (mate d 0 false (mate d 0 true i)):ZMod d)=
      (baseLabel d i:ZMod d)+1 := by
  rcases base_cycle_nat hd hi with h|⟨h,hwrap⟩
  · rw [h,Nat.cast_add,Nat.cast_one]
  · rw [h,Nat.cast_zero]
    have hh:=congrArg (fun m:ℕ=>(m:ZMod d)) hwrap
    simpa using hh.symm

lemma mate_even_start {d start i:ℕ}(he:start%2=0)(x:Bool):
    mate d start x i=mate d 0 x i := by
  have h:(start+i)%2=i%2:=by omega
  simp [mate,h]

lemma mate_odd_start {d start i:ℕ}(ho:start%2=1)(x:Bool):
    mate d start x i=mate d 0 (!x) i := by
  cases x <;> simp only [mate,color,Bool.false_eq_true,ite_false,ite_true,
    Bool.not_false,Bool.not_true,zero_add] <;>
    split_ifs <;> omega

/-- The colour-offset label reverses the base cyclic direction exactly
when the accepted suffix starts at an odd absolute position. -/
def cycleLabel (d start i:ℕ):ZMod d :=
  if start%2=0 then (baseLabel d i:ZMod d) else -(baseLabel d i:ZMod d)

theorem cycleLabel_increment {d start i:ℕ}[NeZero d](hd:2 ≤ d)(hi:i < d):
    cycleLabel d start (mate d start false (mate d start true i))=
      cycleLabel d start i+1 := by
  by_cases he:start%2=0
  · simp only [cycleLabel,ite_eq_left he,mate_even_start he]
    exact base_cycle_mod hd hi
  · have ho:start%2=1:=by omega
    simp only [cycleLabel,ite_eq_right he,mate_odd_start ho,
      Bool.not_false,Bool.not_true]
    let j:=mate d 0 true (mate d 0 false i)
    have hj:j < d:=mate_lt (mate_lt hi false) true
    have hcycle:=base_cycle_mod hd hj
    have hback:mate d 0 false (mate d 0 true j)=i:=by
      unfold j
      rw [mate_involutive (mate_lt hi false) true,mate_involutive hi false]
    rw [hback] at hcycle
    change -(baseLabel d j:ZMod d)=-(baseLabel d i:ZMod d)+1
    rw [hcycle]
    abel

theorem cycleLabel_injective {d start:ℕ}[NeZero d](hd:2 ≤ d):
    Function.Injective (fun i:Fin d=>cycleLabel d start i.val) := by
  intro i j h
  have he:(baseLabel d i.val:ZMod d)=(baseLabel d j.val:ZMod d) := by
    unfold cycleLabel at h
    split_ifs at h with hpar
    · exact h
    · exact neg_injective h
  have hv:=congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (baseLabel_lt (by omega) i.isLt),
      ZMod.val_natCast_of_lt (baseLabel_lt (by omega) j.isLt)] at hv
  exact Fin.ext (baseLabel_injective i.isLt j.isLt hv)

theorem cycleLabel_bijective {d start:ℕ}[NeZero d](hd:2 ≤ d):
    Function.Bijective (fun i:Fin d=>cycleLabel d start i.val) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨cycleLabel_injective hd,by simp [ZMod.card]⟩

#print axioms mate_involutive
#print axioms unmatched_lift
#print axioms cycleLabel_increment
#print axioms cycleLabel_bijective
end OptimalModPR
