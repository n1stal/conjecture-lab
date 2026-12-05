module
public import SSCycleCodeBase
@[expose] public section
namespace SSGraphIntersections.UnionCounterexample
open Finset
open scoped Classical

lemma payload_pair {β : Type*} [DecidableEq β] {S : Finset β} {x y:β}
    (h2:S.card=2) (hx:x∈S) (hy:y∈S) (hxy:x≠y) : S={x,y} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact hx
    · rwa [Finset.mem_singleton.mp hz]
  · simp [h2,hxy]

lemma payload_other {β : Type*} [DecidableEq β] {S:Finset β} {x:β} (h2:S.card=2) :
    ∃y∈S,y≠x := by
  obtain ⟨y,hy,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x}:Finset β).card < S.card by simp [h2])
  exact ⟨y,hy,by simpa using hn⟩

/-- The three two-point sets are either identical, or are precisely the
three edges of a genuine triangle on distinct witnesses. -/
theorem payload_triangle {β : Type*} [DecidableEq β] {A B C : Finset β}
    (hA:A.card=2) (hB:B.card=2) (hC:C.card=2)
    (hu:A∪B=A∪C) (hv:A∪C=B∪C) :
    (A=B ∧ A=C) ∨ ∃x y z:β,x≠y ∧ x≠z ∧ y≠z ∧ A={x,y} ∧ B={x,z} ∧ C={y,z} := by
  by_cases h:A=B
  · left
    refine ⟨h,?_⟩
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro c hc
      have : c∈A∪B := hu ▸ mem_union.mpr (Or.inr hc)
      simpa [h] using this
    · omega
  right
  have nf : ∃y∈A,y∉B := by
    by_contra! hn
    exact h (Finset.eq_of_subset_of_card_le hn (by omega))
  have ng : ∃z∈B,z∉A := by
    by_contra! hn
    exact h (Finset.eq_of_subset_of_card_le hn (by omega)).symm
  obtain ⟨y,hyA,hyB⟩ := nf
  obtain ⟨z,hzB,hzA⟩ := ng
  have hyz : y≠z := fun hh=>hyB (hh ▸ hzB)
  have hyC : y∈C := by
    have hh:y∈A∪C := mem_union.mpr (Or.inl hyA)
    rw [hv] at hh
    exact (mem_union.mp hh).resolve_left hyB
  have hzC : z∈C := by
    have hh:z∈A∪B := mem_union.mpr (Or.inr hzB)
    rw [hu] at hh
    exact (mem_union.mp hh).resolve_left hzA
  have hCs := payload_pair hC hyC hzC hyz
  obtain ⟨x,hxA,hxy⟩ := payload_other (x:=y) hA
  have hxz : x≠z := by rintro rfl;exact hzA hxA
  have hxB : x∈B := by
    have hh : x∈A∪C := mem_union.mpr (Or.inl hxA)
    rw [hv] at hh
    apply (mem_union.mp hh).resolve_right
    simp [hCs,hxy,hxz]
  exact ⟨x,y,z,hxy,hxz,hyz,payload_pair hA hxA hyA hxy,
    payload_pair hB hxB hzB hxz,hCs⟩

def payloadNext {β : Type*} [DecidableEq β] (A B:Finset β) : Finset β :=
  if A=B then A else (A\B)∪(B\A)

theorem payload_next_eq {β : Type*} [DecidableEq β] {A B C:Finset β}
    (hA:A.card=2) (hB:B.card=2) (hC:C.card=2)
    (hu:A∪B=A∪C) (hv:A∪C=B∪C) : C=payloadNext A B := by
  obtain ⟨rfl,rfl⟩|⟨x,y,z,hxy,hxz,hyz,rfl,rfl,rfl⟩ :=
    payload_triangle hA hB hC hu hv
  · simp [payloadNext]
  · have hn : ({x,y}:Finset β) ≠ {x,z} := by
      intro eq
      have hy : y∈({x,y}:Finset β) := by simp
      rw [eq] at hy
      simp [hxy.symm,hyz] at hy
    ext t
    simp only [payloadNext,if_neg hn,mem_sdiff,mem_insert,mem_singleton,mem_union]
    grind

/-- More than three distinct pairwise-intersecting edges all have a common endpoint. -/
theorem many_payloads_star {β : Type*} [DecidableEq β] (E : Finset (Finset β))
    (hN : 4≤E.card) (h2 : ∀A∈E,A.card=2)
    (meet : ∀A∈E,∀B∈E,∃v,v∈A ∧ v∈B) : ∃v:β,∀A∈E,v∈A := by
  obtain ⟨A,hA⟩ := Finset.card_pos.mp (by omega : 0<E.card)
  obtain ⟨x,y,hxy,ha⟩ := Finset.card_eq_two.mp (h2 A hA)
  by_cases hx : ∀B∈E,x∈B
  · exact ⟨x,hx⟩
  by_cases hy : ∀C∈E,y∈C
  · exact ⟨y,hy⟩
  push Not at hx hy
  obtain ⟨B,hB,hxB⟩ := hx
  obtain ⟨C,hC,hyC⟩ := hy
  have twoA (D : Finset β) (hd:D∈E) : x∈D ∨ y∈D := by
    obtain ⟨a,ha',hd'⟩ := meet A hA D hd
    simp only [ha,mem_insert,mem_singleton] at ha'
    rcases ha' with rfl|rfl
    · exact Or.inl hd'
    · exact Or.inr hd'
  have hyB := (twoA B hB).resolve_left hxB
  have hxC := (twoA C hC).resolve_right hyC
  obtain ⟨z,hzB,hzy⟩ := payload_other (x:=y) (h2 B hB)
  have hzx : z≠x := by rintro rfl;exact hxB hzB
  have hb := payload_pair (h2 B hB) hyB hzB hzy.symm
  have twoB (D : Finset β) (hd:D∈E) : y∈D ∨ z∈D := by
    obtain ⟨a,ha',hd'⟩ := meet B hB D hd
    simp only [hb,mem_insert,mem_singleton] at ha'
    rcases ha' with rfl|rfl
    · exact Or.inl hd'
    · exact Or.inr hd'
  have hzC := (twoB C hC).resolve_left hyC
  have hc := payload_pair (h2 C hC) hxC hzC hzx.symm
  have twoC (D : Finset β) (hd:D∈E) : x∈D ∨ z∈D := by
    obtain ⟨a,ha',hd'⟩ := meet C hC D hd
    simp only [hc,mem_insert,mem_singleton] at ha'
    rcases ha' with rfl|rfl
    · exact Or.inl hd'
    · exact Or.inr hd'
  have sub : E ⊆ {A,B,C} := by
    intro D hd
    rcases twoA D hd with xd|yd
    · by_cases yd:y∈D
      · simp [payload_pair (h2 D hd) xd yd hxy,ha]
      · have zd := (twoB D hd).resolve_left yd
        simp [payload_pair (h2 D hd) xd zd hzx.symm,hc]
    · by_cases xd:x∈D
      · simp [payload_pair (h2 D hd) xd yd hxy,ha]
      · have zd := (twoC D hd).resolve_left xd
        simp [payload_pair (h2 D hd) yd zd hzy.symm,hb]
  have hbound : ({A,B,C}:Finset (Finset β)).card≤3 := by
    calc
      _ ≤ ({B,C}:Finset (Finset β)).card+1 := Finset.card_insert_le _ _
      _ ≤ ({C}:Finset (Finset β)).card+1+1 := by
        exact Nat.add_le_add_right (Finset.card_insert_le _ _) _
      _ = _ := by simp
  have := (Finset.card_le_card sub).trans hbound
  omega

end SSGraphIntersections.UnionCounterexample
