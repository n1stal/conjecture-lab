module
public import FMPShapeGeometry
public import FMPPosetCoproduct
@[expose] public section
namespace FMPShifted
open Finset
noncomputable section
set_option maxHeartbeats 1000000
variable (S:Shape)

def ConvexCells (U:Finset S.Cell):Prop:=
  ∀ x∈U,∀ y∈U,∀ z: S.Cell,Shape.cellLE x z → Shape.cellLE z y → z∈U

theorem col_ge_row (x:S.Cell):Shape.row x ≤ Shape.col x:=by
  unfold Shape.col
  have h:=S.relcol_pos x
  omega

theorem col_lt_outer (x:S.Cell):Shape.col x < Shape.row x + S.L (Shape.row x):=by
  unfold Shape.col
  have h:=S.relcol_le x
  have hp:=S.relcol_pos x
  omega

theorem inner_le_col (x:S.Cell):Shape.row x + S.M (Shape.row x) ≤ Shape.col x:=by
  unfold Shape.col
  have h:=S.relcol_gt_inner x
  omega

theorem cell_at_col (i c:ℕ) (hi:i < S.n) (hl:i + S.M i ≤ c)(hu:c < i + S.L i):
    ∃ x:S.Cell,Shape.row x=i ∧ Shape.col x=c:=by
  let x:=S.mkCell i (c + 1-i) hi (by omega) (by omega)
  refine ⟨x,?_,?_⟩
  · rfl
  · change i+(c + 1-i)-1=c
    omega

theorem interpolate_cell (x y:S.Cell)(i:ℕ)
    (hxi:Shape.row x ≤ i)(hiy:i ≤ Shape.row y)(hxy:Shape.col x ≤ Shape.col y):
    ∃ z:S.Cell,Shape.row z=i ∧ Shape.col z=max (Shape.col x) i ∧
      Shape.cellLE x z ∧ Shape.cellLE z y :=by
  have hi:i < S.n:=lt_of_le_of_lt hiy (S.row_lt y)
  have hc:max (Shape.col x) i ≤ Shape.col y:=max_le hxy (hiy.trans (col_ge_row S y))
  have ho:=S.outer_endpoint_mono i (Shape.row y) hiy (S.row_lt y)
  have hu:max (Shape.col x) i < i + S.L i:=by
    have hl:=col_lt_outer S y
    omega
  have hL:i + S.M i ≤ max (Shape.col x) i:=by
    by_cases hir:i < S.r
    · have hm:=S.inner_endpoint_mono (Shape.row x) i hxi hir
      exact (hm.trans (inner_le_col S x)).trans (le_max_left _ _)
    · rw [S.inner_zero i (by omega),add_zero]
      exact le_max_right _ _
  obtain ⟨z,hzr,hzc⟩:=cell_at_col S i (max (Shape.col x) i) hi hL hu
  exact ⟨z,hzr,hzc,⟨by omega,by rw [hzc];exact le_max_left _ _⟩,⟨by omega,by omega⟩⟩

def rowSet (U:Finset S.Cell)(i:ℕ):Finset S.Cell:=U.filter (fun x=> Shape.row x=i)

def rowCols (U:Finset S.Cell)(i:ℕ):Finset ℕ:=(rowSet S U i).image Shape.col

theorem mem_rowCols {U:Finset S.Cell}{i c:ℕ}:
    c∈rowCols S U i↔∃x∈U,Shape.row x=i ∧ Shape.col x=c :=by
  simp only [rowCols,rowSet,mem_image,mem_filter]
  constructor
  · rintro ⟨x,⟨hx,hrow⟩,rfl⟩
    exact ⟨x,hx,hrow,rfl⟩
  · rintro ⟨x,hx,hr,hc⟩
    exact ⟨x,⟨hx,hr⟩,hc⟩

def minCol (U:Finset S.Cell)(i:ℕ):ℕ:=if h:(rowCols S U i).Nonempty then (rowCols S U i).min' h else 0
def maxCol (U:Finset S.Cell)(i:ℕ):ℕ:=if h:(rowCols S U i).Nonempty then (rowCols S U i).max' h else 0

theorem minCol_mem {U:Finset S.Cell}{i:ℕ}(h:(rowCols S U i).Nonempty):
    minCol S U i∈rowCols S U i:=by
  rw [minCol,dite_eq_left h]
  exact Finset.min'_mem _ h

theorem maxCol_mem {U:Finset S.Cell}{i:ℕ}(h:(rowCols S U i).Nonempty):
    maxCol S U i∈rowCols S U i:=by
  rw [maxCol,dite_eq_left h]
  exact Finset.max'_mem _ h

theorem minCol_le {U:Finset S.Cell}{i c:ℕ}(h:c∈rowCols S U i):
    minCol S U i ≤ c:=by
  rw [minCol,dite_eq_left (show (rowCols S U i).Nonempty from ⟨c,h⟩)]
  exact Finset.min'_le _ _ h

theorem le_maxCol {U:Finset S.Cell}{i c:ℕ}(h:c∈rowCols S U i):
    c ≤ maxCol S U i:=by
  rw [maxCol,dite_eq_left (show (rowCols S U i).Nonempty from ⟨c,h⟩)]
  exact Finset.le_max' _ _ h

theorem rowCols_interval {U:Finset S.Cell}(hU:ConvexCells S U){i c:ℕ}
    (h:(rowCols S U i).Nonempty):
    c∈rowCols S U i↔minCol S U i ≤ c ∧ c ≤ maxCol S U i:=by
  refine ⟨fun hc=>⟨minCol_le S hc,le_maxCol S hc⟩,?_⟩
  rintro ⟨hc1,hc2⟩
  obtain ⟨x,hx,hxr,hxc⟩:=(mem_rowCols S).mp (minCol_mem S h)
  obtain ⟨y,hy,hyr,hyc⟩:=(mem_rowCols S).mp (maxCol_mem S h)
  obtain ⟨z,hzr,hzc⟩:=cell_at_col S i c (by rw [←hxr];exact S.row_lt x)
    (by have hh:=inner_le_col S x;rw [hxr] at hh;omega) (by have hh:=col_lt_outer S y;rw [hyr] at hh;omega)
  exact (mem_rowCols S).mpr ⟨z,hU x hx y hy z ⟨by omega,by omega⟩ ⟨by omega,by omega⟩,hzr,hzc⟩

theorem maxCol_anti {U:Finset S.Cell}(hU:ConvexCells S U){i j:ℕ}(hij:i ≤ j)
    (hi:(rowCols S U i).Nonempty)(hj:(rowCols S U j).Nonempty):
    maxCol S U j ≤ maxCol S U i:=by
  by_contra! h
  obtain ⟨x,hx,hxr,hxc⟩:=(mem_rowCols S).mp (maxCol_mem S hi)
  obtain ⟨y,hy,hyr,hyc⟩:=(mem_rowCols S).mp (maxCol_mem S hj)
  have ho:=S.outer_endpoint_mono i j hij (by rw [←hyr];exact S.row_lt y)
  obtain ⟨z,hzr,hzc⟩:=cell_at_col S i (Shape.col y) (by rw [←hxr];exact S.row_lt x)
    (by have hh:=inner_le_col S x;rw [hxr] at hh;omega) (by have hh:=col_lt_outer S y;rw [hyr] at hh;omega)
  have hz:=hU x hx y hy z ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
  have hh:=le_maxCol S ((mem_rowCols S).mpr ⟨z,hz,hzr,hzc⟩)
  omega

theorem minCol_bound {U:Finset S.Cell}(hU:ConvexCells S U){i j:ℕ}(hij:i ≤ j)
    (hi:(rowCols S U i).Nonempty)(hj:(rowCols S U j).Nonempty):
    minCol S U j ≤ max (minCol S U i) j:=by
  by_contra! hh
  obtain ⟨x,hx,hxr,hxc⟩:=(mem_rowCols S).mp (minCol_mem S hi)
  obtain ⟨y,hy,hyr,hyc⟩:=(mem_rowCols S).mp (minCol_mem S hj)
  obtain ⟨z,hzr,hzc,hxz,hzy⟩:=interpolate_cell S x y j (by omega) (by omega) (by omega)
  have hz:=hU x hx y hy z hxz hzy
  have hmin:=minCol_le S ((mem_rowCols S).mpr ⟨z,hz,hzr,hzc⟩)
  omega

theorem row_min_ge {U:Finset S.Cell}{i:ℕ}(hi:(rowCols S U i).Nonempty):
    i ≤ minCol S U i:=by
  obtain ⟨x,_,hr,hc⟩:=(mem_rowCols S).mp (minCol_mem S hi)
  have h:=col_ge_row S x
  omega

theorem row_min_le_max {U:Finset S.Cell}{i:ℕ}(hi:(rowCols S U i).Nonempty):
    minCol S U i ≤ maxCol S U i:=minCol_le S (maxCol_mem S hi)

theorem row_max_lt_n {U:Finset S.Cell}{i:ℕ}(hi:(rowCols S U i).Nonempty):i < S.n :=by
  obtain ⟨x,_,hr,_⟩:=(mem_rowCols S).mp (maxCol_mem S hi)
  have h:=S.row_lt x
  omega

theorem crossing_adjacent {U:Finset S.Cell}(hU:ConvexCells S U)(x y:S.Cell)
    (hx:x∈U)(hy:y∈U)(hxy:Shape.cellLE x y)(i:ℕ)
    (hxi:Shape.row x ≤ i)(hiy:i + 1 ≤ Shape.row y):
    ∃ z∈U,∃ w∈U,Shape.row z=i ∧ Shape.row w=i + 1 ∧ Shape.cellLE z w:=by
  obtain ⟨z,hzr,hzc,hxz,hzy⟩:=interpolate_cell S x y i hxi (by omega) hxy.2
  obtain ⟨w,hwr,hwc,hxw,hwy⟩:=interpolate_cell S x y (i + 1) (by omega) hiy hxy.2
  refine ⟨z,hU x hx y hy z hxz hzy,w,hU x hx y hy w hxw hwy,hzr,hwr,?_⟩
  exact ⟨by omega,by rw [hzc,hwc];exact max_le_max_left _ (by omega)⟩

#print axioms crossing_adjacent
end
end FMPShifted
