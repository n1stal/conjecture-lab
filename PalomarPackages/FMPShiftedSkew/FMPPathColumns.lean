module
public import FMPRowPath
@[expose] public section
namespace FMPShifted
noncomputable section
open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

theorem stepIndex_lt_iff (P Q:Point) (H:NEPath P Q) (j:Fin (Q.1-P.1)) (t:ℕ):
    stepIndex P Q H j<t ↔ j.val<(H.val.filter (·<t)).card := by
  constructor
  · intro h
    have hs:(H.val.filter (·<stepIndex P Q H j+1))⊆H.val.filter (·<t):=by
      intro a ha
      have hm:=mem_filter.mp ha
      exact mem_filter.mpr ⟨hm.1,by omega⟩
    have hh:=card_le_card hs
    have hc:=pathX_step P H.val (stepIndex P Q H j)
    rw [ite_eq_left (stepIndex_mem _ _ _ _),pathX_at_step] at hc
    unfold pathX at hc
    omega
  · intro h
    by_contra hn
    have hs:(H.val.filter (·<t))⊆H.val.filter (·<stepIndex P Q H j):=by
      intro a ha
      have hm:=mem_filter.mp ha
      exact mem_filter.mpr ⟨hm.1,by omega⟩
    have hh:=card_le_card hs
    rw [filter_before_step] at hh
    omega

def colLo (P Q:Point) (H:NEPath P Q) (j:Fin (Q.1-P.1+1)):ℕ :=
  if h:j.val=0 then P.2 else stepHeight P Q H ⟨j.val-1,by omega⟩

def colHi (P Q:Point) (H:NEPath P Q) (j:Fin (Q.1-P.1+1)):ℕ :=
  if h:j.val<Q.1-P.1 then stepHeight P Q H ⟨j.val,h⟩ else Q.2

theorem colLo_bounds (P Q:Point) (H:NEPath P Q) (j:Fin (Q.1-P.1+1)):
    P.2≤colLo P Q H j ∧ colLo P Q H j≤Q.2:=by
  unfold colLo
  split
  · exact ⟨le_rfl,H.property.2.2.2⟩
  · exact stepHeight_bounds _ _ _ _
theorem colHi_bounds (P Q:Point) (H:NEPath P Q) (j:Fin (Q.1-P.1+1)):
    P.2≤colHi P Q H j ∧ colHi P Q H j≤Q.2:=by
  unfold colHi
  split
  · exact stepHeight_bounds _ _ _ _
  · exact ⟨H.property.2.2.2,le_rfl⟩
theorem colLo_le_colHi (P Q:Point) (H:NEPath P Q) (j:Fin (Q.1-P.1+1)):
    colLo P Q H j≤colHi P Q H j:=by
  unfold colLo colHi
  split
  · split
    · exact (stepHeight_bounds _ _ _ _).1
    · exact H.property.2.2.2
  · split
    · apply stepHeight_mono
      change j.val-1≤j.val
      omega
    · exact (stepHeight_bounds _ _ _ _).2

theorem colLo_next_eq_colHi (P Q:Point) (H:NEPath P Q) (j:Fin (Q.1-P.1))
    (h:j.val+1<Q.1-P.1+1):
    colLo P Q H ⟨j.val+1,h⟩=colHi P Q H ⟨j.val,by omega⟩ := by
  unfold colLo colHi
  simp [j.isLt]

/-- Exact vertical interval of vertices at any horizontal coordinate. -/
theorem path_column_iff (P Q:Point) (H:NEPath P Q) (j:Fin (Q.1-P.1+1)) (y:ℕ):
    (within P Q (P.1+j.val+y) ∧ pathX P H.val (P.1+j.val+y)=P.1+j.val) ↔
    colLo P Q H j≤y ∧ y≤colHi P Q H j := by
  let t:=P.1+j.val+y
  change (within P Q t ∧ pathX P H.val t=P.1+j.val)↔_
  constructor
  · rintro ⟨ht,hX⟩
    have hc:(H.val.filter (·<t)).card=j.val:=by unfold pathX at hX;omega
    have hY:pathY P H.val t=y:=by unfold pathY;rw [hX];dsimp [t];omega
    have hy:=pathY_bounds P Q H t ht
    constructor
    · unfold colLo
      split
      · omega
      · rename_i hj
        let k:Fin (Q.1-P.1):=⟨j.val-1,by omega⟩
        have hk:k.val<(H.val.filter (·<t)).card:=by rw [hc];dsimp [k];omega
        have hlt:stepIndex P Q H k<t:=(stepIndex_lt_iff _ _ _ _ _).mpr hk
        rw [stepIndex_height] at hlt
        dsimp [t,k] at hlt
        omega
    · unfold colHi
      split
      · rename_i hj
        let k:Fin (Q.1-P.1):=⟨j.val,hj⟩
        have hk:¬k.val<(H.val.filter (·<t)).card:=by rw [hc];dsimp [k];omega
        have hle:t≤stepIndex P Q H k:=Nat.le_of_not_gt (fun h=>hk ((stepIndex_lt_iff _ _ _ _ _).mp h))
        rw [stepIndex_height] at hle
        dsimp [t,k] at hle
        omega
      · omega
  · rintro ⟨hlo,hhi⟩
    have hylo: P.2≤y:=(colLo_bounds P Q H j).1.trans hlo
    have hyhi:y≤Q.2:=hhi.trans (colHi_bounds P Q H j).2
    have hx:P.1≤Q.1:=H.property.2.2.1
    have ht:within P Q t:=by unfold within level;dsimp [t];omega
    refine ⟨ht,?_⟩
    have hlo':j.val≤(H.val.filter (·<t)).card:=by
      by_cases hj:j.val=0
      · omega
      · let k:Fin (Q.1-P.1):=⟨j.val-1,by omega⟩
        have hl:stepHeight P Q H k≤y:=by simpa [colLo,hj,k] using hlo
        have hlt:stepIndex P Q H k<t:=by rw [stepIndex_height];dsimp [t,k] at *;omega
        have hh:=(stepIndex_lt_iff _ _ _ _ _).mp hlt
        dsimp [k] at hh
        omega
    have hhi':(H.val.filter (·<t)).card≤j.val:=by
      by_cases hj:j.val<Q.1-P.1
      · let k:Fin (Q.1-P.1):=⟨j.val,hj⟩
        have hh:y≤stepHeight P Q H k:=by simpa [colHi,hj,k] using hhi
        have hle:t≤stepIndex P Q H k:=by rw [stepIndex_height];dsimp [t,k] at *;omega
        have hn:¬stepIndex P Q H k<t:=by omega
        have hh':=mt (stepIndex_lt_iff _ _ _ _ _).mpr hn
        dsimp [k] at hh'
        omega
      · have hh:=card_filter_le H.val (·<t)
        rw [H.property.2.1] at hh
        omega
    unfold pathX
    omega

#print axioms path_column_iff
end
end FMPShifted
