module
public import DKEhrhart
@[expose] public section
namespace DK
open Finset BigOperators
def Stable {N:ℕ} (S:Finset (Fin N)) : Prop :=
  ∀ i∈S,∀ j∈S,i≠j→nxt i=j ∨ nxt j=i
lemma nxt_ne {N:ℕ} (hN:4≤N) (i:Fin N) : nxt i≠i := by
  let : NeZero N:=⟨by omega⟩
  intro h
  have he:i+1=i+0:=by simpa [nxt,finRotate_apply] using h
  have hz:(1:Fin N)=0:=add_left_cancel he
  have hv:=congrArg Fin.val hz
  change 1%N=0 at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega
lemma nxt_two_ne {N:ℕ} (hN:4≤N) (i:Fin N) : nxt (nxt i)≠i := by
  let : NeZero N:=⟨by omega⟩
  intro h
  have he:i+((1:Fin N)+1)=i+0:=by
    simpa [nxt,finRotate_apply,add_assoc] using h
  have hz:(1:Fin N)+1=0:=add_left_cancel he
  have hv:=congrArg Fin.val hz
  simp [Fin.val_add,Nat.mod_eq_of_lt (show 1<N by omega),Nat.mod_eq_of_lt (show 2<N by omega)] at hv
lemma nxt_three_ne {N:ℕ} (hN:4≤N) (i:Fin N) : nxt (nxt (nxt i))≠i := by
  let : NeZero N:=⟨by omega⟩
  intro h
  have he:i+((1:Fin N)+1+1)=i+0:=by
    simpa [nxt,finRotate_apply,add_assoc] using h
  have hz:(1:Fin N)+1+1=0:=add_left_cancel he
  have hv:=congrArg Fin.val hz
  simp [Fin.val_add,Nat.mod_eq_of_lt (show 1<N by omega),Nat.mod_eq_of_lt (show 2<N by omega),Nat.mod_eq_of_lt (show 3<N by omega)] at hv
lemma stable_edge_only {N:ℕ} (hN:4≤N) {S:Finset (Fin N)} (hS:Stable S)
    (i:Fin N) (hi:i∈S) (hj:nxt i∈S) : S={i,nxt i} := by
  ext k
  simp only [mem_insert,mem_singleton]
  constructor
  · intro hk
    by_contra! h
    have ha:=hS i hi k hk h.1.symm
    have hb:=hS (nxt i) hj k hk h.2.symm
    rcases ha with he|he
    · exact h.2 he.symm
    · rcases hb with he'|he'
      · rw [←he'] at he
        exact nxt_three_ne hN i he
      · exact nxt_ne hN i (he'.symm.trans he)
  · rintro (rfl|rfl) <;> assumption
lemma stable_empty {N:ℕ} : Stable (∅:Finset (Fin N)) := by simp [Stable]
lemma stable_single {N:ℕ} (i:Fin N) : Stable ({i}:Finset (Fin N)) := by
  intro a ha b hb h
  simp only [mem_singleton] at ha hb
  exact False.elim (h (ha.trans hb.symm))
lemma stable_pair {N:ℕ} (i:Fin N) : Stable ({i,nxt i}:Finset (Fin N)) := by
  intro a ha b hb h
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact False.elim (h rfl)
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact False.elim (h rfl)
theorem stable_classification {N:ℕ} (hN:4≤N) (S:Finset (Fin N)) :
    Stable S ↔ S=∅ ∨ (∃ i,S={i}) ∨ ∃ i,S={i,nxt i} := by
  constructor
  · intro hS
    by_cases h:S=∅
    · exact Or.inl h
    · obtain ⟨i,hi⟩:=nonempty_iff_ne_empty.mpr h
      by_cases hs:S={i}
      · exact Or.inr (Or.inl ⟨i,hs⟩)
      · have hj:∃ j∈S,j≠i:=by
          by_contra! hh
          apply hs
          ext j
          simp only [mem_singleton]
          exact ⟨hh j,fun e=>e ▸ hi⟩
        obtain ⟨j,hj,hji⟩:=hj
        rcases hS i hi j hj hji.symm with he|he
        · exact Or.inr (Or.inr ⟨i,stable_edge_only hN hS i hi (he.symm ▸ hj)⟩)
        · exact Or.inr (Or.inr ⟨j,stable_edge_only hN hS j hj (he.symm ▸ hi)⟩)
  · rintro (rfl|⟨i,rfl⟩|⟨i,rfl⟩)
    · exact stable_empty
    · exact stable_single i
    · exact stable_pair i
lemma pair_card {N:ℕ} (hN:4≤N) (i:Fin N) : ({i,nxt i}:Finset (Fin N)).card=2 := by
  rw [card_insert_of_notMem,card_singleton]
  simp only [mem_singleton]
  exact Ne.symm (nxt_ne hN i)
lemma pair_injective {N:ℕ} (hN:4≤N) {i j:Fin N} (h:({i,nxt i}:Finset (Fin N))={j,nxt j}) : i=j := by
  have hi:i∈({j,nxt j}:Finset (Fin N)):=by rw [←h];simp
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with he|he
  · exact he
  · have hn:nxt i∈({j,nxt j}:Finset (Fin N)):=by rw [←h];simp
    simp only [mem_insert,mem_singleton] at hn
    rcases hn with hh|hh
    · rw [he] at hh
      exact False.elim (nxt_two_ne hN j hh)
    · have := (nxt (n:=N)).injective hh
      exact this
def StableSets (N:ℕ) := {S:Finset (Fin N) // Stable S}
noncomputable instance stableFintype (N:ℕ) : Fintype (StableSets N) := by
  classical
  unfold StableSets
  exact Fintype.ofFinite _
def Generator (N:ℕ) := Unit ⊕ (Fin N ⊕ Fin N)
def generatorMap {N:ℕ} : Generator N→StableSets N
  | .inl _=>⟨∅,stable_empty⟩
  | .inr (.inl i)=>⟨{i},stable_single i⟩
  | .inr (.inr i)=>⟨{i,nxt i},stable_pair i⟩
lemma generatorMap_injective {N:ℕ} (hN:4≤N) : Function.Injective (generatorMap (N:=N)) := by
  intro a b h
  have hv:=congrArg Subtype.val h
  cases a with
  | inl a=>
    cases b with
    | inl b=>cases a;cases b;rfl
    | inr b=>
      cases b with
      | inl b=>simp [generatorMap] at hv
      | inr b=>
        have hh:=congrArg Finset.card hv
        simp [generatorMap,pair_card hN] at hh
  | inr a=>
    cases b with
    | inl b=>
      cases a with
      | inl a=>simp [generatorMap] at hv
      | inr a=>
        have hh:=congrArg Finset.card hv
        simp [generatorMap,pair_card hN] at hh
    | inr b=>
      cases a with
      | inl a=>
        cases b with
        | inl b=>
          congr 2
          simpa [generatorMap] using hv
        | inr b=>
          have hh:=congrArg Finset.card hv
          simp [generatorMap,pair_card hN] at hh
      | inr a=>
        cases b with
        | inl b=>
          have hh:=congrArg Finset.card hv
          simp [generatorMap,pair_card hN] at hh
        | inr b=>
          congr 2
          exact pair_injective hN hv
lemma generatorMap_surjective {N:ℕ} (hN:4≤N) : Function.Surjective (generatorMap (N:=N)) := by
  intro S
  rcases (stable_classification hN S.1).mp S.2 with h|⟨i,h⟩|⟨i,h⟩
  · exact ⟨Sum.inl (),Subtype.ext h.symm⟩
  · exact ⟨Sum.inr (Sum.inl i),Subtype.ext h.symm⟩
  · exact ⟨Sum.inr (Sum.inr i),Subtype.ext h.symm⟩
noncomputable def generatorEquiv {N:ℕ} (hN:4≤N) : Generator N≃StableSets N :=
  Equiv.ofBijective generatorMap ⟨generatorMap_injective hN,generatorMap_surjective hN⟩
#print axioms stable_classification
#print axioms generatorEquiv
end DK
