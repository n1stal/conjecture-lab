module
public import FMPMixedSources
public import FMPColumnOrder
@[expose] public section
namespace FMPShifted
noncomputable section
open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

abbrev IsDiag (S:Shape) (x:S.Cell):Prop := S.r≤ Shape.row x∧Shape.relcol x=1

theorem cell_nonDiag_gt_sourceX (S:Shape) (x:S.Cell) (h:¬IsDiag S x):
    sourceX S x.1<Shape.relcol x:=by
  have hc:=S.relcol_gt_inner x
  have hp:=S.relcol_pos x
  change S.M x.1.val<Shape.relcol x at hc
  by_cases hi:x.1.val<S.r
  · simpa [sourceX,hi] using hc
  · have hfree:S.r≤ x.1.val:=by omega
    have hb:Shape.relcol x≠1:=fun hb=>h ⟨hfree,hb⟩
    simp only [sourceX,ite_eq_right hi]
    omega

def stepOfCell (S:Shape) (x:S.Cell) (h:¬IsDiag S x):
    Fin (S.L x.1.val-sourceX S x.1):=
  ⟨Shape.relcol x-sourceX S x.1-1,by
    have h1:=cell_nonDiag_gt_sourceX S x h
    have h2:=S.relcol_le x
    change Shape.relcol x≤S.L x.1.val at h2
    omega⟩

theorem stepOfCell_recovers (S:Shape) (x:S.Cell) (h:¬IsDiag S x):
    stepCell S x.1 (stepOfCell S x h)=x := by
  apply S.cell_ext
  · exact rfl
  · rw [stepCell_relcol]
    have hs:=cell_nonDiag_gt_sourceX _ _ h
    dsimp [stepOfCell]
    omega

theorem diagCell_recovers (S:Shape) (x:S.Cell) (h:IsDiag S x):
    diagCell S x.1 h.1=x:=by
  apply S.cell_ext
  · rfl
  · exact h.2.symm

abbrev IdPaths (S:Shape) {t:ℕ} (h:MixedSources S t) :=
  PathFamily (shapeSrc S h) (shapeSink S t) (Equiv.refl _)

def cellHeight (S:Shape) {t:ℕ} (h:MixedSources S t) (F:IdPaths S h) (x:S.Cell):ℕ :=
  if hd:IsDiag S x then h.val x.1
  else stepHeight _ _ (F x.1) (stepOfCell S x hd)

theorem cellHeight_bounds (S:Shape) {t:ℕ} (h:MixedSources S t) (F:IdPaths S h) (x:S.Cell):
    Shape.row x≤cellHeight S h F x∧cellHeight S h F x≤t-1+Shape.row x:=by
  unfold cellHeight
  split
  · exact h.property.2.1 x.1
  · have hs:=stepHeight_bounds _ _ (F x.1) (stepOfCell S x (by assumption))
    exact ⟨(h.property.2.1 x.1).1.trans hs.1,hs.2⟩

def decodeEntry (S:Shape) {t:ℕ} (ht:0<t) (h:MixedSources S t) (F:IdPaths S h) (x:S.Cell):Fin t:=
  ⟨cellHeight S h F x-Shape.row x,by have hh:=cellHeight_bounds S h F x;omega⟩

theorem decodeEntry_height (S:Shape) {t:ℕ} (ht:0<t) (h:MixedSources S t) (F:IdPaths S h) (x:S.Cell):
    (decodeEntry S ht h F x).val+Shape.row x=cellHeight S h F x:=by
  have hh:=cellHeight_bounds S h F x
  unfold decodeEntry
  exact Nat.sub_add_cancel hh.1

theorem cellHeight_diag (S:Shape) {t:ℕ} (h:MixedSources S t) (F:IdPaths S h) (i:Fin S.n)
    (hi:S.r≤ i.val):
    cellHeight S h F (diagCell S i hi)=h.val i:=by
  have hd:IsDiag S (diagCell S i hi):=⟨hi,rfl⟩
  unfold cellHeight
  rw [dite_eq_left hd]
  rfl

theorem stepCell_nonDiag (S:Shape) (i:Fin S.n) (j:Fin (S.L i.val-sourceX S i)):
    ¬IsDiag S (stepCell S i j) := by
  intro hd
  have hh:=hd.2
  rw [stepCell_relcol] at hh
  have hs:=sourceX_pos S i
  omega

theorem cellHeight_step (S:Shape) {t:ℕ} (h:MixedSources S t) (F:IdPaths S h) (i:Fin S.n)
    (j:Fin (S.L i.val-sourceX S i)):
    cellHeight S h F (stepCell S i j)=stepHeight _ _ (F i) j:=by
  unfold cellHeight
  rw [dite_eq_right (stepCell_nonDiag S i j)]
  change stepHeight _ _ (F i) (stepOfCell S (stepCell S i j) (stepCell_nonDiag S i j))=stepHeight _ _ (F i) j
  congr 1
  apply Fin.ext
  dsimp [stepOfCell,stepCell,Shape.mkCell,Shape.relcol]
  omega

theorem decode_fill_entry (S:Shape) {t:ℕ} (ht:0<t) (f:S.OrderMaps t) (x:S.Cell):
    decodeEntry S ht (fillSourceChoices S f) (fillPaths S f) x=f.val x := by
  have hh:=decodeEntry_height S ht (fillSourceChoices S f) (fillPaths S f) x
  by_cases hd:IsDiag S x
  · have he:=diagCell_recovers S x hd
    have hh':cellHeight S (fillSourceChoices S f) (fillPaths S f) x=(f.val x).val+Shape.row x:=by
      have hi:S.r≤ x.1.val:=hd.1
      calc
        _=cellHeight S (fillSourceChoices S f) (fillPaths S f) (diagCell S x.1 hi):=
          congrArg (cellHeight S (fillSourceChoices S f) (fillPaths S f)) he.symm
        _=fillingHeight S f x.1:=cellHeight_diag _ _ _ _ _
        _=(f.val (diagCell S x.1 hi)).val+x.1.val:=fillingHeight_free S f x.1 hi
        _=_:=by rw [he];rfl
    apply Fin.ext
    omega
  · let j:=stepOfCell S x hd
    have he:=stepOfCell_recovers S x hd
    have hh':cellHeight S (fillSourceChoices S f) (fillPaths S f) x=(f.val x).val+Shape.row x:=by
      rw [←he,cellHeight_step,fillPaths_stepHeight]
      rfl
    apply Fin.ext
    omega

theorem decode_rowWeak (S:Shape) {t:ℕ} (ht:0<t) (h:MixedSources S t) (F:IdPaths S h):
    S.RowWeak (decodeEntry S ht h F) := by
  intro x y hrow hcol
  have hx:=decodeEntry_height S ht h F x
  have hy:=decodeEntry_height S ht h F y
  have he:x.1=y.1:=Fin.ext hrow
  have hheight:cellHeight S h F x≤cellHeight S h F y:=by
    by_cases hd:IsDiag S x
    · have hi:S.r≤ x.1.val:=hd.1
      have h₁:cellHeight S h F x=h.val x.1:=
        (congrArg (cellHeight S h F) (diagCell_recovers S x hd).symm).trans (cellHeight_diag S h F x.1 hi)
      rw [h₁,he]
      unfold cellHeight
      split
      · exact le_rfl
      · exact (stepHeight_bounds _ _ (F y.1) _).1
    · have hxnd:=cell_nonDiag_gt_sourceX S x hd
      have hynd:¬IsDiag S y:=by
        intro hy
        have hh:=sourceX_pos S x.1
        have hb:=hy.2
        omega
      -- transport the common row index before comparing horizontal step indices
      rcases x with ⟨i,x⟩
      rcases y with ⟨j,y⟩
      change i=j at he
      subst j
      unfold cellHeight
      rw [dite_eq_right hd,dite_eq_right hynd]
      apply stepHeight_mono
      change Shape.relcol (⟨i,x⟩:S.Cell)-sourceX S i-1≤
        Shape.relcol (⟨i,y⟩:S.Cell)-sourceX S i-1
      omega
  change (decodeEntry S ht h F x).val≤(decodeEntry S ht h F y).val
  omega

theorem colHi_cellHeight (S:Shape) {t:ℕ} (h:MixedSources S t) (F:IdPaths S h)
    (i:Fin S.n) (x:ℕ) (hx:sourceX S i≤x) (hx':x<S.L i.val):
    absHi _ _ (F i) x ⟨hx,hx'.le⟩=
      cellHeight S h F (S.mkCell i.val (x+1) i.isLt
        (by have hh:=sourceX_ge_inner S i;omega) (by omega)) := by
  let j:Fin (S.L i.val-sourceX S i):=⟨x-sourceX S i,by omega⟩
  have he:stepCell S i j=
      S.mkCell i.val (x+1) i.isLt (by have hh:=sourceX_ge_inner S i;omega) (by omega):=by
    apply S.cell_ext
    · rfl
    · simp only [stepCell_relcol,Shape.mkCell_relcol]
      dsimp [j];omega
  rw [←he,cellHeight_step]
  unfold absHi colHi colIndex
  change (if a:x-sourceX S i<S.L i.val-sourceX S i then stepHeight _ _ (F i) ⟨x-sourceX S i,a⟩ else _) = _
  rw [dite_eq_left j.isLt]
  rfl

theorem colLo_cellHeight (S:Shape) {t:ℕ} (h:MixedSources S t) (F:IdPaths S h)
    (i:Fin S.n) (x:ℕ) (hx:sourceX S i≤x) (hx':x≤S.L i.val) (hm:S.M i.val<x):
    absLo _ _ (F i) x ⟨hx,hx'⟩=
      cellHeight S h F (S.mkCell i.val x i.isLt hm hx') := by
  by_cases he:x=sourceX S i
  · have hf:S.r≤ i.val:=by
      by_contra hn
      have hfixed:i.val<S.r:=by omega
      have hs:sourceX S i=S.M i.val:=by simp [sourceX,hfixed]
      omega
    have hs:sourceX S i=1:=by simp [sourceX,show ¬i.val<S.r by omega]
    have hx1:x=1:=he.trans hs
    clear he
    subst x
    have he':S.mkCell i.val 1 i.isLt hm hx'=diagCell S i hf:=by apply S.cell_ext <;> rfl
    rw [he',cellHeight_diag]
    unfold absLo colLo colIndex
    simp [shapeSrc,hs]
  · let j:Fin (S.L i.val-sourceX S i):=⟨x-sourceX S i-1,by omega⟩
    have hh:stepCell S i j=S.mkCell i.val x i.isLt hm hx':=by
      apply S.cell_ext
      · rfl
      · simp only [stepCell_relcol,Shape.mkCell_relcol]
        dsimp [j]
        omega
    rw [←hh,cellHeight_step]
    unfold absLo colLo colIndex
    change (if a:x-sourceX S i=0 then _ else stepHeight _ _ (F i) ⟨x-sourceX S i-1,by change x-sourceX S i-1<S.L i.val-sourceX S i;omega⟩)=_
    rw [dite_eq_right (by omega)]
    rfl
end
end FMPShifted
