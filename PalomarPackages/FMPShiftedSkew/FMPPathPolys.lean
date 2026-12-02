module
public import FMPMixedLGV
public import FMPBinomial
@[expose] public section
namespace FMPShifted
noncomputable section
open Finset Polynomial FMPAlgebra
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

def fixedEntryP (S:Shape) (i j:ℕ):Polynomial ℚ :=
  if S.M j≤ S.L i then chooseP ((S.L i:ℤ)-(S.M j:ℤ)-1+(i:ℤ)-(j:ℤ)) (S.L i-S.M j)
  else 0

def freeEntryP (S:Shape) (i:ℕ):Polynomial ℚ :=
  chooseP ((S.L i:ℤ)+(i:ℤ)-(S.n:ℤ)) (S.L i-1)

def tailEntryP (S:Shape) (i:ℕ):Polynomial ℚ :=
  chooseP ((S.L i:ℤ)+(i:ℤ)-(S.r:ℤ)-1) (S.L i-1)

def fixedPolys (S:Shape):List (Fin S.n→Polynomial ℚ):=
  List.ofFn (fun j:Fin S.r=>fun i:Fin S.n=>fixedEntryP S i.val j.val)

def freeCol (S:Shape) (s:ℕ):Fin S.n→ℚ :=
  fun i=>(freeEntryP S i.val).eval (s:ℚ)

def baseCols (S:Shape):List (Fin S.n→ℚ) :=
  ((List.range (S.n-S.r-1)).reverse).map (freeCol S)

def tailVec (S:Shape):Fin S.n→Polynomial ℚ := fun i=>tailEntryP S i.val

theorem outer_staircase (S:Shape) (i:Fin S.n):S.n≤ S.L i.val+i.val := by
  have hn:0<S.n:=by have hi:=i.isLt;omega
  have hh:=S.outer_endpoint_mono i.val (S.n-1) (by have hi:=i.isLt;omega) (by omega)
  have hp:=S.outer_pos (S.n-1) (by omega)
  omega

theorem path_count_choose (P Q:Point) (hx:P.1≤Q.1) (hl:level P≤level Q):
    (Nat.card (NEPath P Q):ℚ)=Ring.choose ((level Q-level P:ℕ):ℚ) (Q.1-P.1) := by
  rw [path_count,Ring.choose_natCast]
  by_cases hy:P.2≤Q.2
  · rw [ite_eq_left ⟨hx,hy⟩]
  · rw [ite_eq_right (fun h=>hy h.2)]
    have hlt:level Q-level P<Q.1-P.1:=by unfold level at *;omega
    rw [Nat.choose_eq_zero_of_lt hlt]

theorem shapeSrc_fixed (S:Shape) {t:ℕ} (h:MixedSources S t) (j:Fin S.n) (hj:j.val<S.r):
    shapeSrc S h j=(S.M j.val,j.val):=by simp [shapeSrc,sourceX,hj,h.property.2.2 j hj]

theorem shapeSrc_free (S:Shape) {t:ℕ} (h:MixedSources S t) (j:Fin S.n) (hj:S.r≤ j.val):
    shapeSrc S h j=(1,h.val j):=by simp [shapeSrc,sourceX,show ¬j.val<S.r by omega]

theorem fixed_entry_eval (S:Shape) {t:ℕ} (ht:0<t) (h:MixedSources S t)
    (i j:Fin S.n) (hj:j.val<S.r):
    (fixedEntryP S i.val j.val).eval (t:ℚ)=
      (Nat.card (NEPath (shapeSrc S h j) (shapeSink S t i)):ℚ) := by
  rw [shapeSrc_fixed S h j hj]
  let P:Point:=(S.M j.val,j.val)
  let Q:Point:=shapeSink S t i
  change (fixedEntryP S i.val j.val).eval (t:ℚ)=(Nat.card (NEPath P Q):ℚ)
  by_cases hx:S.M j.val≤ S.L i.val
  · have hl:level P≤level Q:=by
      dsimp [P,Q,shapeSink,level]
      by_cases hij:i.val≤ j.val
      · have hh:=S.outer_endpoint_mono i.val j.val hij j.isLt
        have hm:=S.nonempty j.val j.isLt
        omega
      · omega
    rw [fixedEntryP,ite_eq_left hx,chooseP_eval,path_count_choose P Q hx hl]
    have harg:(t:ℤ)+(S.L i.val:ℤ)-(S.M j.val:ℤ)-1+(i.val:ℤ)-(j.val:ℤ)=
        ((level Q-level P:ℕ):ℤ):=by
      have ht':(t-1:ℕ)+1=t:=by omega
      dsimp [P,Q,shapeSink,level] at *
      omega
    have hrat := congrArg (fun z:ℤ => (z:ℚ)) harg
    push_cast at hrat
    congr 1
    push_cast
    linarith only [hrat]
  · rw [fixedEntryP,ite_eq_right hx,eval_zero,path_count]
    have hbad:¬(P.1≤Q.1∧P.2≤Q.2):=fun hh=>hx hh.1
    rw [ite_eq_right hbad]
    rfl

def freeOffset (S:Shape) {t:ℕ} (h:MixedSources S t) (j:Fin S.n):ℕ :=
  t+S.n-2-h.val j

theorem free_offset_bound (S:Shape) {t:ℕ} (ht:0<t) (h:MixedSources S t) (j:Fin S.n)
    (hj:S.r≤ j.val):freeOffset S h j < t+(S.n-S.r)-1 := by
  have hh:=h.property.2.1 j
  have hn:=j.isLt
  have hr:=S.hr
  unfold freeOffset
  omega

theorem free_entry_eval (S:Shape) {t:ℕ} (ht:0<t) (h:MixedSources S t)
    (i j:Fin S.n) (hj:S.r≤ j.val):
    freeCol S (freeOffset S h j) i=
      (Nat.card (NEPath (shapeSrc S h j) (shapeSink S t i)):ℚ) := by
  rw [shapeSrc_free S h j hj]
  let P:Point:=(1,h.val j)
  let Q:Point:=shapeSink S t i
  have hx:P.1≤Q.1:=S.outer_pos i.val i.isLt
  have hb:=h.property.2.1 j
  have hjn:=j.isLt
  have hs:=outer_staircase S i
  have hl:level P≤level Q:=by
    dsimp [P,Q,shapeSink,level]
    omega
  have hoff:freeOffset S h j+h.val j=t+S.n-2:=by
    unfold freeOffset
    omega
  unfold freeCol freeEntryP
  rw [chooseP_eval,path_count_choose P Q hx hl]
  have hi:((freeOffset S h j:ℤ)+(S.L i.val:ℤ)+(i.val:ℤ)-(S.n:ℤ))=
      ((level Q-level P:ℕ):ℤ):=by
    have ht':t-1+1=t:=by omega
    have htn:t+S.n-2+2=t+S.n:=by omega
    dsimp [P,Q,shapeSink,level] at *
    omega
  have hrat := congrArg (fun z:ℤ => (z:ℚ)) hi
  push_cast at hrat
  congr 1
  push_cast
  linarith only [hrat]

theorem free_tail_shift (S:Shape) (hq:0<S.n-S.r) (x:ℕ) (i:Fin S.n):
    freeCol S (S.n-S.r-1+x) i=(tailVec S i).eval (x:ℚ):=by
  unfold freeCol freeEntryP tailVec tailEntryP
  rw [chooseP_eval,chooseP_eval]
  have hr:=S.hr
  have hz:S.n-S.r-1+S.r+1=S.n:=by omega
  congr 1
  push_cast
  exact_mod_cast (show (S.n-S.r-1:ℕ)+(x:ℤ)+((S.L i.val:ℤ)+(i.val:ℤ)-(S.n:ℤ))=
    (x:ℤ)+((S.L i.val:ℤ)+(i.val:ℤ)-(S.r:ℤ)-1) by omega)

#print axioms fixed_entry_eval
#print axioms free_entry_eval
end
end FMPShifted
