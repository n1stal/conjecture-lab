module
public import FMPConvexGeometry
@[expose] public section
namespace FMPShifted
open Finset
noncomputable section
set_option maxHeartbeats 1000000
variable (S:Shape) (U:Finset S.Cell) (a b:ℕ)

def AdjacentLink (i:ℕ):Prop :=
  ∃ x∈U,∃ y∈U,Shape.row x=i ∧ Shape.row y=i+ 1 ∧ Shape.cellLE x y

structure RowBlock : Prop where
  lohi : a≤ b
  bounded : ∀x∈U,a≤ Shape.row x ∧ Shape.row x≤ b
  allRows : ∀i,a≤ i→i≤ b→(rowCols S U i).Nonempty
  linked : ∀i,a≤ i→i< b→AdjacentLink S U i

def blockL (i:ℕ):ℕ := maxCol S U (a+ i)+ 1-(a+ i)
def blockM (i:ℕ):ℕ := minCol S U (a+ i)-(a+ i)
def blockN :ℕ := b-a+ 1

theorem block_row_nonempty (h:RowBlock S U a b){i:ℕ}(hi:i< blockN a b):
    (rowCols S U (a+ i)).Nonempty := by
  have hb:=h.lohi
  unfold blockN at hi
  exact h.allRows _ (by omega) (by omega)

theorem blockL_pos (h:RowBlock S U a b){i:ℕ}(hi:i< blockN a b):
    0< blockL S U a i := by
  have hr:=block_row_nonempty S U a b h hi
  have hm:=row_min_ge S hr
  have hx:=row_min_le_max S hr
  unfold blockL
  omega

theorem block_nonempty (h:RowBlock S U a b){i:ℕ}(hi:i< blockN a b):
    blockM S U a i< blockL S U a i :=by
  have hr:=block_row_nonempty S U a b h hi
  have hm:=row_min_ge S hr
  have hx:=row_min_le_max S hr
  unfold blockM blockL
  omega

theorem blockL_strict (hU:ConvexCells S U)(h:RowBlock S U a b){i j:ℕ}
    (hij:i< j)(hj:j< blockN a b):blockL S U a j< blockL S U a i :=by
  have hi:=hij.trans hj
  have hir:=block_row_nonempty S U a b h hi
  have hjr:=block_row_nonempty S U a b h hj
  have hm:=maxCol_anti S hU (show a+ i≤ a+ j by omega) hir hjr
  have hjge:=row_min_ge S hjr
  have hjmx:=row_min_le_max S hjr
  have hige:=row_min_ge S hir
  have himx:=row_min_le_max S hir
  unfold blockL
  omega

theorem blockM_strict (hU:ConvexCells S U)(h:RowBlock S U a b){i j:ℕ}
    (hij:i< j)(hj:j< blockN a b)(hpos:0< blockM S U a j):
    blockM S U a j< blockM S U a i :=by
  have hi:=hij.trans hj
  have hir:=block_row_nonempty S U a b h hi
  have hjr:=block_row_nonempty S U a b h hj
  have hm:=minCol_bound S hU (show a+ i≤ a+ j by omega) hir hjr
  have hige:=row_min_ge S hir
  have hjge:=row_min_ge S hjr
  unfold blockM at *
  omega

def blockR :ℕ := Nat.find (show ∃i:ℕ,i=blockN a b ∨ blockM S U a i=0 from ⟨blockN a b,Or.inl rfl⟩)

theorem blockR_le :blockR S U a b≤ blockN a b:=by
  unfold blockR
  exact Nat.find_min' _ (Or.inl rfl)

theorem blockM_positive {i:ℕ}(hi:i< blockR S U a b):0< blockM S U a i:=by
  by_contra! hh
  have hzero:blockM S U a i=0:=by omega
  have hl:blockR S U a b≤ i:=by
    unfold blockR
    exact Nat.find_min' _ (Or.inr hzero)
  omega

theorem blockM_zero (hU:ConvexCells S U)(h:RowBlock S U a b){i:ℕ}
    (hi:blockR S U a b≤ i)(hin:i< blockN a b):blockM S U a i=0 :=by
  have hp:blockR S U a b=blockN a b ∨ blockM S U a (blockR S U a b)=0:=by
    unfold blockR
    exact Nat.find_spec (p := fun i:ℕ => i=blockN a b ∨ blockM S U a i=0) _
  have hz:=hp.resolve_left (by omega)
  by_contra! hne
  have hpos:0< blockM S U a i:=by omega
  rcases eq_or_lt_of_le hi with he|hlt
  · rw [←he] at hpos;omega
  · have hlt':=blockM_strict S U a b hU h hlt hin hpos
    omega

def blockShape (hU:ConvexCells S U)(h:RowBlock S U a b):Shape where
  n:=blockN a b
  r:=blockR S U a b
  L:=blockL S U a
  M:=fun i=>if i< blockR S U a b then blockM S U a i else 0
  hr:=blockR_le S U a b
  outer_pos:=fun i hi=>blockL_pos S U a b h hi
  outer_strict:=fun i j hij hj=>blockL_strict S U a b hU h hij hj
  inner_pos:=by
    intro i hi
    rw [ite_eq_left hi]
    exact blockM_positive S U a b hi
  inner_strict:=by
    intro i j hij hj
    rw [ite_eq_left (hij.trans hj),ite_eq_left hj]
    exact blockM_strict S U a b hU h hij (hj.trans_le (blockR_le S U a b)) (blockM_positive S U a b hj)
  inner_zero:=by intro i hi;rw [ite_eq_right (not_lt.mpr hi)]
  nonempty:=by
    intro i hi
    by_cases hr:i< blockR S U a b
    · rw [ite_eq_left hr];exact block_nonempty S U a b h hi
    · rw [ite_eq_right hr];exact blockL_pos S U a b h hi

theorem blockShape_M (hU:ConvexCells S U)(h:RowBlock S U a b){i:ℕ}(hi:i< blockN a b):
    (blockShape S U a b hU h).M i=blockM S U a i :=by
  change (if i<blockR S U a b then blockM S U a i else 0)=blockM S U a i
  by_cases hr:i< blockR S U a b
  · rw [ite_eq_left hr]
  · rw [ite_eq_right hr,blockM_zero S U a b hU h (by omega) hi]

theorem blockShape_connected (hU:ConvexCells S U)(h:RowBlock S U a b):
    (blockShape S U a b hU h).Connected :=by
  intro i hi
  change i+ 1< blockN a b at hi
  rw [blockShape_M S U a b hU h (by omega : i< blockN a b)]
  change blockM S U a i≤ blockL S U a (i+ 1)
  have hh:=h.lohi
  unfold blockN at hi
  obtain ⟨x,hx,y,hy,hxr,hyr,hxy⟩:=h.linked (a+ i) (by omega) (by omega)
  have hx':Shape.col x∈rowCols S U (a+ i):=(mem_rowCols S).mpr ⟨x,hx,hxr,rfl⟩
  have hy':Shape.col y∈rowCols S U (a+(i+ 1)):=(mem_rowCols S).mpr ⟨y,hy,by omega,rfl⟩
  have hm:=minCol_le S hx'
  have hmax:=le_maxCol S hy'
  have hxy':=hxy.2
  unfold blockL blockM
  omega

def blockForward (hU:ConvexCells S U)(h:RowBlock S U a b)(x:↥U):
    (blockShape S U a b hU h).Cell :=by
  let i:=Shape.row x.val-a
  have hb:=h.bounded x.val x.property
  have hi:i< blockN a b:=by unfold i blockN;omega
  have hrow:a+ i=Shape.row x.val:=by unfold i;omega
  have hm:Shape.col x.val∈rowCols S U (a+ i):=(mem_rowCols S).mpr ⟨x.val,x.property,hrow.symm,rfl⟩
  have hlo:=minCol_le S hm
  have hhi:=le_maxCol S hm
  have hc:=S.relcol_pos x.val
  refine (blockShape S U a b hU h).mkCell i (Shape.relcol x.val) hi ?_ ?_
  · rw [blockShape_M S U a b hU h hi]
    unfold blockM
    unfold Shape.col at hlo
    omega
  · change Shape.relcol x.val≤ blockL S U a i
    unfold blockL
    unfold Shape.col at hhi
    omega

theorem blockForward_row (hU:ConvexCells S U)(h:RowBlock S U a b)(x:↥U):
    Shape.row (blockForward S U a b hU h x)=Shape.row x.val-a:=rfl

theorem blockForward_relcol (hU:ConvexCells S U)(h:RowBlock S U a b)(x:↥U):
    Shape.relcol (blockForward S U a b hU h x)=Shape.relcol x.val:=rfl

theorem blockForward_bijective (hU:ConvexCells S U)(h:RowBlock S U a b):
    Function.Bijective (blockForward S U a b hU h) :=by
  constructor
  · intro x y he
    apply Subtype.ext
    apply S.cell_ext
    · have hx:=h.bounded x.val x.property
      have hy:=h.bounded y.val y.property
      have hr:=congrArg Shape.row he
      rw [blockForward_row,blockForward_row] at hr
      omega
    · have hc:=congrArg Shape.relcol he
      rw [blockForward_relcol,blockForward_relcol] at hc
      exact hc
  · intro y
    let i:=Shape.row y
    let j:=a+ i
    let c:=a+ Shape.col y
    have hi:=y.1.isLt
    change i< blockN a b at hi
    have hr:=block_row_nonempty S U a b h hi
    have hymin:=row_min_ge S hr
    have hyminmax:=row_min_le_max S hr
    have h1: minCol S U j≤ c:=by
      have hp:=(blockShape S U a b hU h).relcol_gt_inner y
      change (blockShape S U a b hU h).M i< Shape.relcol y at hp
      rw [blockShape_M S U a b hU h hi] at hp
      unfold blockM at hp
      unfold j c Shape.col i at *
      have hpos:0< Shape.relcol y:=(blockShape S U a b hU h).relcol_pos y
      omega
    have h2:c≤ maxCol S U j:=by
      have hp:=(blockShape S U a b hU h).relcol_le y
      change Shape.relcol y≤ blockL S U a i at hp
      unfold blockL at hp
      unfold j c Shape.col i at *
      have hpos:0< Shape.relcol y:=(blockShape S U a b hU h).relcol_pos y
      omega
    obtain ⟨x,hx,hxr,hxc⟩:=(mem_rowCols S).mp ((rowCols_interval S hU hr).mpr ⟨h1,h2⟩)
    refine ⟨⟨x,hx⟩,?_⟩
    apply (blockShape S U a b hU h).cell_ext
    · rw [blockForward_row]
      change Shape.row x-a=Shape.row y
      dsimp [j,i] at hxr
      omega
    · rw [blockForward_relcol]
      change Shape.relcol x=Shape.relcol y
      unfold j c i Shape.col at *
      have hxpos:=S.relcol_pos x
      have hypos:=(blockShape S U a b hU h).relcol_pos y
      omega

def blockEquiv (hU:ConvexCells S U)(h:RowBlock S U a b):
    ↥U ≃ (blockShape S U a b hU h).Cell :=
  Equiv.ofBijective _ (blockForward_bijective S U a b hU h)

theorem blockEquiv_rel (hU:ConvexCells S U)(h:RowBlock S U a b)(x y:↥U):
    Shape.cellLE x.val y.val↔Shape.cellLE (blockEquiv S U a b hU h x) (blockEquiv S U a b hU h y):=by
  have hx:=h.bounded x.val x.property
  have hy:=h.bounded y.val y.property
  have hxr:=blockForward_row S U a b hU h x
  have hyr:=blockForward_row S U a b hU h y
  have hxc:=blockForward_relcol S U a b hU h x
  have hyc:=blockForward_relcol S U a b hU h y
  change Shape.cellLE x.val y.val↔Shape.cellLE (blockForward S U a b hU h x) (blockForward S U a b hU h y)
  simp only [Shape.cellLE,Shape.col,hxr,hyr,hxc,hyc]
  have hxpos:=S.relcol_pos x.val
  have hypos:=S.relcol_pos y.val
  omega

#print axioms blockEquiv_rel
#print axioms blockShape_connected
end
end FMPShifted
