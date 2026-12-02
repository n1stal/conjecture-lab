module
public import FMPPath
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Fin
@[expose] public section
namespace FMPShifted
noncomputable section
open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

def stepIndex (P Q:Point) (H:NEPath P Q) (j:Fin (Q.1-P.1)):ℕ :=
  H.val.orderEmbOfFin H.property.2.1 j

theorem stepIndex_mem (P Q:Point) (H:NEPath P Q) (j:Fin (Q.1-P.1)):
    stepIndex P Q H j ∈H.val :=
  orderEmbOfFin_mem _ _ _

theorem stepIndex_strict (P Q:Point) (H:NEPath P Q):StrictMono (stepIndex P Q H) :=
  (H.val.orderEmbOfFin H.property.2.1).strictMono

theorem stepIndex_within (P Q:Point) (H:NEPath P Q) (j:Fin (Q.1-P.1)):
    within P Q (stepIndex P Q H j) := by
  have h:=mem_Ico.mp (H.property.1 (stepIndex_mem P Q H j))
  exact ⟨h.1,h.2.le⟩

theorem filter_before_step (P Q:Point) (H:NEPath P Q) (j:Fin (Q.1-P.1)):
    (H.val.filter (·<stepIndex P Q H j)).card=j.val := by
  let e:=H.val.orderIsoOfFin H.property.2.1
  have hEq:H.val.filter (·<stepIndex P Q H j)=(Iio j).image (stepIndex P Q H):=by
    ext a
    constructor
    · intro ha
      have hh:=mem_filter.mp ha
      let k:=e.symm ⟨a,hh.1⟩
      have hk:stepIndex P Q H k=a:=congrArg Subtype.val (e.apply_symm_apply ⟨a,hh.1⟩)
      refine mem_image.mpr ⟨k,?_,hk⟩
      apply mem_Iio.mpr
      exact (stepIndex_strict P Q H).lt_iff_lt.mp (hk ▸ hh.2)
    · intro ha
      obtain ⟨k,hk,rfl⟩:=mem_image.mp ha
      exact mem_filter.mpr ⟨stepIndex_mem _ _ _ _,stepIndex_strict _ _ _ (mem_Iio.mp hk)⟩
  rw [hEq,card_image_of_injective _ (stepIndex_strict P Q H).injective,Fin.card_Iio]

theorem pathX_at_step (P Q:Point) (H:NEPath P Q) (j:Fin (Q.1-P.1)):
    pathX P H.val (stepIndex P Q H j)=P.1+j.val := by
  simp [pathX,filter_before_step]
def stepHeight (P Q:Point) (H:NEPath P Q) (j:Fin (Q.1-P.1)):ℕ :=
  pathY P H.val (stepIndex P Q H j)

theorem stepHeight_mono (P Q:Point) (H:NEPath P Q):Monotone (stepHeight P Q H):=by
  intro i j hij
  apply pathY_mono_interval
  · exact stepIndex_within _ _ _ _
  · exact stepIndex_within _ _ _ _
  · exact (stepIndex_strict _ _ _).monotone hij

theorem stepHeight_bounds (P Q:Point) (H:NEPath P Q) (j:Fin (Q.1-P.1)):
    P.2≤stepHeight P Q H j ∧ stepHeight P Q H j≤Q.2 :=
  pathY_bounds P Q H _ (stepIndex_within _ _ _ _)

theorem stepIndex_height (P Q:Point) (H:NEPath P Q) (j:Fin (Q.1-P.1)):
    stepIndex P Q H j=P.1+j.val+stepHeight P Q H j := by
  have h:=pathX_le_level P Q H (stepIndex P Q H j) (stepIndex_within P Q H j)
  rw [pathX_at_step] at h
  unfold stepHeight pathY
  rw [pathX_at_step]
  omega

/-- A path's horizontal heights, including the endpoint order even when
there are no horizontal steps. -/
def RowHeights (P Q:Point) :=
  {h:Fin (Q.1-P.1)→ℕ // Monotone h ∧ (∀j,P.2≤h j ∧ h j≤Q.2) ∧ P.1≤Q.1 ∧ P.2≤Q.2}

def pathToHeights (P Q:Point) (H:NEPath P Q):RowHeights P Q :=
  ⟨stepHeight P Q H,stepHeight_mono _ _ _,stepHeight_bounds _ _ _,H.property.2.2.1,H.property.2.2.2⟩

def heightSteps (P Q:Point) (h:RowHeights P Q):Finset ℕ :=
  univ.image (fun j:Fin (Q.1-P.1)=>P.1+j.val+h.val j)

theorem heightSteps_strict (P Q:Point) (h:RowHeights P Q):
    StrictMono (fun j:Fin (Q.1-P.1)=>P.1+j.val+h.val j) := by
  intro i j hij
  have hm:=h.property.1 hij.le
  have hlt:i.val<j.val:=hij
  change P.1+i.val+h.val i < P.1+j.val+h.val j
  omega

def heightsToPath (P Q:Point) (h:RowHeights P Q):NEPath P Q := by
  refine ⟨heightSteps P Q h,?_,?_,h.property.2.2.1,h.property.2.2.2⟩
  · intro a ha
    obtain ⟨j,_,rfl⟩:=mem_image.mp ha
    have hb:=h.property.2.1 j
    have hj:=j.isLt
    have hle:=h.property.2.2.1
    apply mem_Ico.mpr
    unfold level
    omega
  · unfold heightSteps
    rw [card_image_of_injective _ (heightSteps_strict _ _ _).injective,card_univ,Fintype.card_fin]

theorem heightsToPath_stepIndex (P Q:Point) (h:RowHeights P Q) (j:Fin (Q.1-P.1)):
    stepIndex P Q (heightsToPath P Q h) j=P.1+j.val+h.val j := by
  have he:(fun j:Fin (Q.1-P.1)=>P.1+j.val+h.val j)=
      (heightsToPath P Q h).val.orderEmbOfFin (heightsToPath P Q h).property.2.1:=
    orderEmbOfFin_unique _ (fun j=>mem_image.mpr ⟨j,mem_univ _,rfl⟩) (heightSteps_strict _ _ _)
  exact (congrFun he j).symm

theorem pathToHeights_left_inv (P Q:Point) (H:NEPath P Q):
    heightsToPath P Q (pathToHeights P Q H)=H := by
  apply Subtype.ext
  change heightSteps P Q (pathToHeights P Q H)=H.val
  unfold heightSteps
  have he:(fun j:Fin (Q.1-P.1)=>P.1+j.val+(pathToHeights P Q H).val j)=stepIndex P Q H:=by
    funext j
    exact (stepIndex_height P Q H j).symm
  rw [he]
  exact image_orderEmbOfFin_univ _ _

theorem pathToHeights_right_inv (P Q:Point) (h:RowHeights P Q):
    pathToHeights P Q (heightsToPath P Q h)=h := by
  apply Subtype.ext
  funext j
  change stepHeight P Q (heightsToPath P Q h) j=h.val j
  unfold stepHeight pathY
  rw [pathX_at_step,heightsToPath_stepIndex]
  omega

def pathHeightEquiv (P Q:Point):NEPath P Q ≃ RowHeights P Q where
  toFun:=pathToHeights P Q
  invFun:=heightsToPath P Q
  left_inv:=pathToHeights_left_inv P Q
  right_inv:=pathToHeights_right_inv P Q

#print axioms pathHeightEquiv
end
end FMPShifted
