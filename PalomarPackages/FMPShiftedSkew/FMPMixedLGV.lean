module
public import FMPMixedGap
@[expose] public section
namespace FMPShifted
noncomputable section
open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

abbrev MixedPathFamily (S:Shape) (t:ℕ) :=
  Σ h:MixedSources S t,{F:IdPaths S h //DisjointPaths (shapeSrc S h) (shapeSink S t) F}

def decodeOrder (S:Shape) {t:ℕ} (ht:0<t) (p:MixedPathFamily S t):S.OrderMaps t:=
  ⟨decodeEntry S ht p.1 p.2.val,
    (S.orderMaps_iff_row_vertical ht _).mpr
      ⟨decode_rowWeak S ht p.1 p.2.val,decode_vertical_of_disjoint S ht p.1 p.2.val p.2.property⟩⟩

def fillMixed (S:Shape) {t:ℕ} (ht:0<t) (f:S.OrderMaps t):MixedPathFamily S t := by
  refine ⟨fillSourceChoices S f,⟨fillPaths S f,?_⟩⟩
  apply disjoint_of_decode_vertical S ht
  intro x y hrow hcol
  rw [decode_fill_entry,decode_fill_entry]
  exact f.property _ _ ((S.cellLE_iff _ _).mpr (by omega))

theorem decode_fill_left_inv (S:Shape) {t:ℕ} (ht:0<t) (f:S.OrderMaps t):
    decodeOrder S ht (fillMixed S ht f)=f := by
  apply Subtype.ext
  funext x
  exact decode_fill_entry S ht f x

theorem fillSource_decode (S:Shape) {t:ℕ} (ht:0<t) (p:MixedPathFamily S t):
    fillSourceChoices S (decodeOrder S ht p)=p.1 := by
  apply Subtype.ext
  funext i
  change fillingHeight S (decodeOrder S ht p) i=p.1.val i
  by_cases hi:i.val<S.r
  · rw [fillingHeight_fixed S _ i hi,p.1.property.2.2 i hi]
  · have hf:S.r≤ i.val:=by omega
    rw [fillingHeight_free S _ i hf]
    have hh:=decodeEntry_height S ht p.1 p.2.val (diagCell S i hf)
    rw [cellHeight_diag] at hh
    exact hh

theorem fillPaths_decode_val (S:Shape) {t:ℕ} (ht:0<t) (p:MixedPathFamily S t) (i:Fin S.n):
    (fillPaths S (decodeOrder S ht p) i).val=(p.2.val i).val := by
  let f:=decodeOrder S ht p
  let P:=shapeSrc S (fillSourceChoices S f) i
  let U:=shapeSrc S p.1 i
  let Q:=shapeSink S t i
  let H:NEPath P Q:=fillPaths S f i
  let K:NEPath U Q:=p.2.val i
  change H.val=K.val
  have hstep (j:Fin (S.L i.val-sourceX S i)):
      stepHeight P Q H j=stepHeight U Q K j:=by
    have hh:=fillPaths_stepHeight S f i j
    have hk:=decodeEntry_height S ht p.1 p.2.val (stepCell S i j)
    rw [cellHeight_step] at hk
    change stepHeight P Q H j=(f.val (stepCell S i j)).val+i.val at hh
    change (f.val (stepCell S i j)).val+i.val=stepHeight U Q K j at hk
    exact hh.trans hk
  have hind (j:Fin (S.L i.val-sourceX S i)):
      stepIndex P Q H j=stepIndex U Q K j := by
    calc
      _=P.1+j.val+stepHeight P Q H j:=stepIndex_height P Q H j
      _=U.1+j.val+stepHeight U Q K j:=congrArg (fun y=>sourceX S i+j.val+y) (hstep j)
      _=stepIndex U Q K j:=(stepIndex_height U Q K j).symm
  have hH:univ.image (stepIndex P Q H)=H.val:=image_orderEmbOfFin_univ _ _
  have hK:univ.image (stepIndex U Q K)=K.val:=image_orderEmbOfFin_univ _ _
  rw [←hH,←hK]
  congr 1
  funext j
  exact hind j

theorem mixedPathFamily_ext (S:Shape) (t:ℕ) {p q:MixedPathFamily S t}
    (hh:p.1=q.1) (h:∀i,(p.2.val i).val=(q.2.val i).val):p=q:=by
  rcases p with ⟨p,P⟩
  rcases q with ⟨q,Q⟩
  change p=q at hh
  subst q
  have he:P=Q:=by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    exact h i
  rw [he]

theorem decode_fill_right_inv (S:Shape) {t:ℕ} (ht:0<t) (p:MixedPathFamily S t):
    fillMixed S ht (decodeOrder S ht p)=p := by
  apply mixedPathFamily_ext
  · exact fillSource_decode S ht p
  · exact fillPaths_decode_val S ht p

def mixedFillingEquiv (S:Shape) {t:ℕ} (ht:0<t):S.OrderMaps t ≃ MixedPathFamily S t where
  toFun:=fillMixed S ht
  invFun:=decodeOrder S ht
  left_inv:=decode_fill_left_inv S ht
  right_inv:=decode_fill_right_inv S ht

/-- The actual shifted skew order-map count equals the sum of mixed-source
LGV determinants, with no path-count or order-polynomial assumption. -/
theorem mixed_lgv_orderCount (S:Shape) {t:ℕ} (ht:0<t):
    (S.orderCount t:ℤ)=
      ∑ h:MixedSources S t,(pathMatrix (shapeSrc S h) (shapeSink S t)).det := by
  classical
  have hh:=Nat.card_congr (mixedFillingEquiv S ht)
  change S.orderCount t=Nat.card (MixedPathFamily S t) at hh
  rw [Nat.card_sigma] at hh
  rw [hh,Nat.cast_sum]
  apply sum_congr rfl
  intro h _
  exact (lgv_ordered (shapeSrc S h) (shapeSink S t)
    (shapeSrc_x_antitone S h) (shapeSrc_y_strict S h) (shapeSink_x_strict S t) (shapeSink_y_strict S t)).symm

#print axioms mixed_lgv_orderCount
end
end FMPShifted
