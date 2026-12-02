module
public import FajtCapacity
@[expose] public section
namespace Fajtlowicz
open scoped BigOperators
variable {V:Type*} [DecidableEq V]
variable {G:SimpleGraph V} [DecidableRel G.Adj] {U:Finset V}

theorem support_replace (R B:Finset V) (a:V) :
    anchorSupport G ((U\R)∪B) a =
    (anchorSupport G U a\R) ∪ (B.filter fun b=>a=b∨G.Adj a b) := by
  ext x
  simp only [support_mem,Finset.mem_union,Finset.mem_sdiff,Finset.mem_filter]
  constructor
  · rintro ⟨(hU|hB),h⟩
    · exact Or.inl ⟨⟨hU.1,h⟩,hU.2⟩
    · exact Or.inr ⟨hB,h⟩
  · rintro (⟨⟨hU,h⟩,hR⟩|⟨hB,h⟩)
    · exact ⟨Or.inl ⟨hU,hR⟩,h⟩
    · exact ⟨Or.inr hB,h⟩

theorem support_replace_private_iff (R B:Finset V) {a w:V} (hw:w∉B) :
    anchorSupport G ((U\R)∪B) a={w} ↔
    anchorSupport G U a\R={w} ∧ ∀ b∈B,a≠b∧¬G.Adj a b := by
  rw [support_replace]
  constructor
  · intro h
    have hFilt : B.filter (fun b=>a=b∨G.Adj a b)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro b hb
      have hmem : b∈(anchorSupport G U a\R)∪(B.filter fun b=>a=b∨G.Adj a b) :=
        Finset.mem_union_right _ hb
      rw [h,Finset.mem_singleton] at hmem
      exact hw (hmem ▸ (Finset.mem_filter.mp hb).1)
    rw [hFilt,Finset.union_empty] at h
    refine ⟨h,?_⟩
    intro b hb
    constructor
    · intro he
      have hh : b∈B.filter (fun b=>a=b∨G.Adj a b) := Finset.mem_filter.mpr ⟨hb,Or.inl he⟩
      rw [hFilt] at hh
      exact Finset.notMem_empty _ hh
    · intro he
      have hh : b∈B.filter (fun b=>a=b∨G.Adj a b) := Finset.mem_filter.mpr ⟨hb,Or.inr he⟩
      rw [hFilt] at hh
      exact Finset.notMem_empty _ hh
  · rintro ⟨h,hB⟩
    rw [h]
    have he : B.filter (fun b=>a=b∨G.Adj a b)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro b hb
      obtain ⟨hb,he⟩ := Finset.mem_filter.mp hb
      exact he.elim (hB b hb).1 (hB b hb).2
    rw [he,Finset.union_empty]

theorem sdiff_one_singleton {S:Finset V} {u w:V} (huw:u≠w) :
    S\{u}={w} ↔ S={w}∨S={u,w} := by
  constructor
  · intro h
    have hw : w∈S := (Finset.mem_sdiff.mp (show w∈S\{u} by rw [h]; simp)).1
    have hsub : S⊆{u,w} := by
      intro x hx
      by_cases hxu:x=u
      · simp [hxu]
      · have hh:x∈S\{u} := Finset.mem_sdiff.mpr ⟨hx,by simp [hxu]⟩
        rw [h] at hh
        simp [Finset.mem_singleton.mp hh]
    by_cases hu:u∈S
    · right
      exact Finset.Subset.antisymm hsub (by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl|rfl; exact hu; exact hw)
    · left
      apply Finset.Subset.antisymm
      · intro x hx
        have hh : x=u∨x=w := by simpa using hsub hx
        exact Finset.mem_singleton.mpr (hh.resolve_left (fun he=>hu (he ▸ hx)))
      · simpa
  · rintro (rfl|rfl) <;> ext a <;> simp <;> aesop

theorem sdiff_two_singleton {S:Finset V} {u v w:V} (huv:u≠v) (huw:u≠w) (hvw:v≠w)
    (hS:S.card≤2) :
    S\{u,v}={w} ↔ S={w}∨S={u,w}∨S={v,w} := by
  constructor
  · intro h
    have hw : w∈S := (Finset.mem_sdiff.mp (show w∈S\{u,v} by rw [h]; simp)).1
    have hsub : S⊆{u,v,w} := by
      intro x hx
      by_cases hxu:x=u
      · simp [hxu]
      · by_cases hxv:x=v
        · simp [hxv]
        · have hh:x∈S\{u,v} := Finset.mem_sdiff.mpr ⟨hx,by simp [hxu,hxv]⟩
          rw [h] at hh
          simp [Finset.mem_singleton.mp hh]
    by_cases hu:u∈S <;> by_cases hv:v∈S
    · have hh : ({u,v,w}:Finset V)⊆S := by
        intro x hx
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl|rfl <;> assumption
      have hc := Finset.card_le_card hh
      simp [huv,huw,hvw] at hc
      omega
    · right; left
      apply Finset.Subset.antisymm
      · intro x hx
        have hh : x=u∨x=v∨x=w := by simpa using hsub hx
        rcases hh with rfl|rfl|rfl
        · simp
        · exact False.elim (hv hx)
        · simp
      · intro x hx
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl <;> assumption
    · right; right
      apply Finset.Subset.antisymm
      · intro x hx
        have hh : x=u∨x=v∨x=w := by simpa using hsub hx
        rcases hh with rfl|rfl|rfl
        · exact False.elim (hu hx)
        · simp
        · simp
      · intro x hx
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl <;> assumption
    · left
      apply Finset.Subset.antisymm
      · intro x hx
        have hh : x=u∨x=v∨x=w := by simpa using hsub hx
        rcases hh with rfl|rfl|rfl
        · exact False.elim (hu hx)
        · exact False.elim (hv hx)
        · simp
      · simpa
  · rintro (rfl|rfl|rfl) <;> ext a <;> simp <;> aesop

end Fajtlowicz
