module
public import FMPShape
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
namespace FMPShifted
noncomputable section
open Finset
set_option linter.unusedSectionVars false

abbrev Point := ℕ×ℕ
def level (P:Point):ℕ:=P.1+P.2

/-- A north-east lattice path is encoded by the global diagonal levels
at which its horizontal steps begin. Each level between the endpoints
supports exactly one unit step; the number of horizontal steps equals
the horizontal displacement. -/
def NEPath (P Q:Point) :=
  {H:Finset ℕ // H⊆Ico (level P) (level Q) ∧ H.card=Q.1-P.1 ∧ P.1≤Q.1 ∧ P.2≤Q.2}

instance (P Q:Point) : Finite (NEPath P Q) :=
  Finite.of_injective (fun H:NEPath P Q=> (⟨H.val,mem_powerset.mpr H.property.1⟩ : ↥((Ico (level P) (level Q)).powerset)))
    (fun _ _ h=>Subtype.ext (congrArg (fun z:↥((Ico (level P) (level Q)).powerset)=>z.val) h))

def within (P Q:Point) (t:ℕ):Prop := level P≤t ∧ t≤level Q

def pathX (P:Point) (H:Finset ℕ) (t:ℕ):ℕ:=P.1+(H.filter (·<t)).card
def pathY (P:Point) (H:Finset ℕ) (t:ℕ):ℕ:=t-pathX P H t

theorem path_count (P Q:Point) :
    Nat.card (NEPath P Q)=if P.1≤Q.1 ∧ P.2≤Q.2 then (level Q-level P).choose (Q.1-P.1) else 0 := by
  classical
  by_cases h:P.1≤Q.1 ∧ P.2≤Q.2
  · rw [ite_eq_left h]
    let E:NEPath P Q ≃ ↥((Ico (level P) (level Q)).powersetCard (Q.1-P.1)) :=
      {toFun:=fun x=>⟨x.val,mem_powersetCard.mpr ⟨x.property.1,x.property.2.1⟩⟩
       invFun:=fun x=>⟨x.val,(mem_powersetCard.mp x.property).1,(mem_powersetCard.mp x.property).2,h.1,h.2⟩
       left_inv:=fun _=>rfl
       right_inv:=fun _=>rfl}
    rw [Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_coe,card_powersetCard,Nat.card_Ico]
  · rw [ite_eq_right h,Nat.card_eq_zero.mpr]
    exact Or.inl ⟨fun p=>h ⟨p.property.2.2.1,p.property.2.2.2⟩⟩

theorem pathX_start (P Q:Point) (H:NEPath P Q):
    pathX P H.val (level P)=P.1 := by
  unfold pathX
  have h:(H.val.filter (·<level P))=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    have h1:=mem_filter.mp ht
    have h2:=mem_Ico.mp (H.property.1 h1.1)
    omega
  simp [h]

theorem pathX_end (P Q:Point) (H:NEPath P Q):
    pathX P H.val (level Q)=Q.1 := by
  unfold pathX
  have h:(H.val.filter (·<level Q))=H.val:=by
    apply filter_eq_self.mpr
    intro t ht
    exact (mem_Ico.mp (H.property.1 ht)).2
  rw [h,H.property.2.1]
  exact Nat.add_sub_of_le H.property.2.2.1

theorem pathX_mono (P:Point) (H:Finset ℕ):Monotone (pathX P H) := by
  intro a b hab
  apply Nat.add_le_add_left
  apply card_le_card
  intro k hk
  exact mem_filter.mpr ⟨(mem_filter.mp hk).1,lt_of_lt_of_le (mem_filter.mp hk).2 hab⟩

theorem pathX_step (P:Point) (H:Finset ℕ) (t:ℕ) :
    pathX P H (t+1)=pathX P H t+if t∈H then 1 else 0 := by
  unfold pathX
  by_cases ht:t∈H
  · rw [ite_eq_left ht]
    have h:(H.filter (·<t+1))=insert t (H.filter (·<t)):=by
      ext k
      simp only [mem_filter,mem_insert]
      by_cases hk:k=t
      · subst k; simp [ht]
      · by_cases hmem:k∈H
        · simp [hmem,hk]; omega
        · simp [hmem,hk]
    rw [h,card_insert_of_notMem (by simp),Nat.add_assoc]
  · rw [ite_eq_right ht,add_zero]
    have h:(H.filter (·<t+1))=H.filter (·<t):=by
      ext k
      simp only [mem_filter]
      by_cases hk:k=t
      · subst k; simp [ht]
      · by_cases hmem:k∈H
        · simp [hmem]; omega
        · simp [hmem]
    rw [h]

theorem pathX_step_le (P:Point) (H:Finset ℕ) (t:ℕ):
    pathX P H (t+1)≤pathX P H t+1:=by
  rw [pathX_step]
  split <;> omega

theorem pathX_le_level (P Q:Point) (H:NEPath P Q) (t:ℕ)
    (ht:within P Q t):pathX P H.val t≤t:=by
  unfold pathX
  have hsub:H.val.filter (·<t)⊆Ico (level P) t:=by
    intro k hk
    exact mem_Ico.mpr ⟨(mem_Ico.mp (H.property.1 (mem_filter.mp hk).1)).1,(mem_filter.mp hk).2⟩
  have h:=card_le_card hsub
  rw [Nat.card_Ico] at h
  unfold level at h
  unfold within level at ht
  omega

theorem pathY_start (P Q:Point) (H:NEPath P Q):
    pathY P H.val (level P)=P.2:=by unfold pathY; rw [pathX_start P Q H]; simp [level]
theorem pathY_end (P Q:Point) (H:NEPath P Q):
    pathY P H.val (level Q)=Q.2:=by unfold pathY; rw [pathX_end P Q H]; simp [level]

theorem pathY_step (P Q:Point) (H:NEPath P Q) (t:ℕ) (ht:within P Q t) :
    pathY P H.val (t+1)=pathY P H.val t+if t∈H.val then 0 else 1:=by
  have h:=pathX_le_level P Q H t ht
  unfold pathY
  rw [pathX_step]
  split <;> omega

theorem pathY_mono_interval (P Q:Point) (H:NEPath P Q) (a b:ℕ)
    (ha:within P Q a) (hb:within P Q b) (hab:a≤b):
    pathY P H.val a≤pathY P H.val b := by
  induction b with
  | zero => have h:a=0:=by omega
            subst a; exact le_rfl
  | succ b ih =>
    by_cases h:a=b+1
    · subst a;exact le_rfl
    · have hb':within P Q b:=by unfold within at *;omega
      have h1:=ih hb' (by omega)
      have h2:=pathY_step P Q H b hb'
      split at h2 <;> omega

theorem pathX_bounds (P Q:Point) (H:NEPath P Q) (t:ℕ)
    (ht:within P Q t): P.1≤pathX P H.val t ∧ pathX P H.val t≤Q.1:=by
  constructor
  · have h:=pathX_mono P H.val ht.1
    rwa [pathX_start P Q H] at h
  · have h:=pathX_mono P H.val ht.2
    rwa [pathX_end P Q H] at h

theorem pathY_bounds (P Q:Point) (H:NEPath P Q) (t:ℕ)
    (ht:within P Q t):P.2≤pathY P H.val t ∧ pathY P H.val t≤Q.2:=by
  have hPQ:level P≤level Q:=by unfold level; exact Nat.add_le_add H.property.2.2.1 H.property.2.2.2
  constructor
  · have h:=pathY_mono_interval P Q H (level P) t ⟨le_rfl,hPQ⟩ ht ht.1
    rwa [pathY_start] at h
  · have h:=pathY_mono_interval P Q H t (level Q) ht ⟨hPQ,le_rfl⟩ ht.2
    rwa [pathY_end] at h

end
end FMPShifted
