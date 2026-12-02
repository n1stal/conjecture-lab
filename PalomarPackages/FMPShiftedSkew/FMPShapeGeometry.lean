module
public import FMPShape
@[expose] public section
namespace FMPShifted
noncomputable section
open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

theorem Shape.outer_endpoint_mono (S:Shape) (i j:ℕ) (hij:i≤j) (hj:j<S.n):
    j+S.L j≤ i+S.L i := by
  induction j with
  | zero => have hi:i=0:=by omega
            subst i;exact le_rfl
  | succ j ih =>
    by_cases h:i=j+1
    · subst i;exact le_rfl
    · have hh:=ih (by omega) (by omega)
      have hs:=S.outer_strict j (j+1) (by omega) hj
      omega

theorem Shape.inner_endpoint_mono (S:Shape) (i j:ℕ) (hij:i≤j) (hj:j<S.r):
    j+S.M j≤ i+S.M i := by
  induction j with
  | zero => have hi:i=0:=by omega
            subst i;exact le_rfl
  | succ j ih =>
    by_cases h:i=j+1
    · subst i;exact le_rfl
    · have hh:=ih (by omega) (by omega)
      have hs:=S.inner_strict j (j+1) (by omega) hj
      omega

theorem Shape.row_lt (S:Shape) (x:S.Cell):Shape.row x<S.n:=x.1.isLt

theorem Shape.cell_ext (S:Shape) (x y:S.Cell)
    (hi:Shape.row x=Shape.row y) (hb:Shape.relcol x=Shape.relcol y):x=y := by
  apply S.cellLE_antisymm
  · apply (S.cellLE_iff x y).mpr
    omega
  · apply (S.cellLE_iff y x).mpr
    omega

def Shape.RowWeak (S:Shape) {t:ℕ} (f:S.Cell→Fin t):Prop :=
  ∀ x y,Shape.row x=Shape.row y→Shape.relcol x≤Shape.relcol y→f x≤f y
def Shape.VerticalWeak (S:Shape) {t:ℕ} (f:S.Cell→Fin t):Prop :=
  ∀ x y,Shape.row y=Shape.row x+1→
    Shape.row x+Shape.relcol x=Shape.row y+Shape.relcol y→f x≤f y

theorem Shape.orderMaps_iff_row_vertical (S:Shape) {t:ℕ} (ht:0<t) (f:S.Cell→Fin t):
    (∀ x y,Shape.cellLE x y→f x≤f y) ↔ S.RowWeak f∧S.VerticalWeak f := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro x y hi hb
      exact h x y ((S.cellLE_iff _ _).mpr (by omega))
    · intro x y hi hb
      exact h x y ((S.cellLE_iff _ _).mpr (by omega))
  · rintro ⟨hrow,hvert⟩ x y hxy
    have hxy':= (S.cellLE_iff x y).mp hxy
    let a:=Shape.row x
    let b:=Shape.row y
    let c:=b+Shape.relcol y
    have hab:a≤b:=hxy'.1
    have ha:a<S.n:=S.row_lt x
    have hb:b<S.n:=S.row_lt y
    have hcx:a+Shape.relcol x≤c:=hxy'.2
    have hxinner:=S.relcol_gt_inner x
    have hyouter:=S.relcol_le y
    have hypos:=S.relcol_pos y
    have hvalid (j:ℕ) (hj:a≤j∧j≤b):j+S.M j<c∧c≤ j+S.L j:=by
      constructor
      · by_cases hr:j<S.r
        · have hm:=S.inner_endpoint_mono a j hj.1 hr
          change S.M a<Shape.relcol x at hxinner
          omega
        · have hm:=S.inner_zero j (by omega)
          dsimp [c]
          omega
      · have hm:=S.outer_endpoint_mono j b hj.2 hb
        change Shape.relcol y≤S.L b at hyouter
        dsimp [c]
        omega
    let z (j:ℕ) (hj:a≤j∧j≤b):S.Cell :=
      S.mkCell j (c-j) (by omega) (by have hh:=(hvalid j hj).1;omega)
        (by have hh:=(hvalid j hj).2;omega)
    have hzrow (j:ℕ) (hj:a≤j∧j≤b):Shape.row (z j hj)=j:=rfl
    have hzcol (j:ℕ) (hj:a≤j∧j≤b):Shape.relcol (z j hj)=c-j:=rfl
    have hzsum (j:ℕ) (hj:a≤j∧j≤b):Shape.row (z j hj)+Shape.relcol (z j hj)=c:=by
      rw [hzrow j hj,hzcol j hj]
      dsimp [c]
      omega
    let g:ℕ→Fin t:=fun j=>if hj:a≤j∧j≤b then f (z j hj) else ⟨0,ht⟩
    have hga:f x≤g a:=by
      have hh:a≤a∧a≤b:=⟨le_rfl,hab⟩
      have hrel:Shape.relcol x≤c-a:=by omega
      change f x≤ if hj:a≤a∧a≤b then f (z a hj) else ⟨0,ht⟩
      rw [dite_eq_left hh]
      exact hrow _ _ (hzrow a hh).symm (by rw [hzcol a hh];exact hrel)
    have hgb:g b=f y:=by
      have hh:a≤b∧b≤b:=⟨hab,le_rfl⟩
      change (if hj:a≤b∧b≤b then f (z b hj) else ⟨0,ht⟩)=f y
      rw [dite_eq_left hh]
      congr 1
      apply S.cell_ext
      · exact hzrow b hh
      · rw [hzcol b hh]
        dsimp [c]
        omega
    have hnext (j:ℕ) (hj:a≤j) (hj':j<b):g j≤g (j+1):=by
      have hh:a≤j∧j≤b:=⟨hj,by omega⟩
      have hh':a≤ j+1∧j+1≤b:=⟨by omega,by omega⟩
      change (if h:a≤j∧j≤b then f (z j h) else ⟨0,ht⟩)≤
        if h:a≤ j+1∧j+1≤b then f (z (j+1) h) else ⟨0,ht⟩
      rw [dite_eq_left hh,dite_eq_left hh']
      exact hvert _ _ (by rw [hzrow j hh,hzrow (j+1) hh']) (by rw [hzsum j hh,hzsum (j+1) hh'])
    have hchain (j:ℕ) (hj:a≤j) (hj':j≤b):g a≤g j:=by
      induction j with
      | zero =>
        have he:a=0:=by omega
        rw [he]
      | succ j ih =>
        by_cases he:a=j+1
        · rw [he]
        · exact (ih (by omega) (by omega)).trans (hnext j (by omega) (by omega))
    exact hga.trans ((hchain b hab le_rfl).trans_eq hgb)

#print axioms Shape.orderMaps_iff_row_vertical
end
end FMPShifted
