/-
Actual Finset arithmetic-intersection
family cardinality, not a surrogate theorem. Depends on credited public prior
source for IsWitnessPair and witness_pair_private. No admitted proof.
-/
module
public import Erdos272Prior

@[expose] public section
namespace Erdos272Eventual
open Finset Erdos272Prior

/-- Universe of unordered link pairs for the actual center. -/
def linkPairs (n c : ℕ) : Finset (Finset ℕ) :=
  ((Icc 1 n).erase c).powersetCard 2

lemma linkPairs_card {n c : ℕ} (hc : c ∈ Icc 1 n) :
    (linkPairs n c).card = (n-1).choose 2 := by
  unfold linkPairs
  rw [Finset.card_powersetCard,Finset.card_erase_of_mem hc]
  simp

/-- Accounting lemma: every forbidden link pair and every good large member
consumes one distinct link-pair token that no centered triple may use.
The remaining large members are precisely the exceptions added to the budget. -/
theorem centered_forbidden_budget_cap {n c cap : ℕ} {F G P : Finset (Finset ℕ)}
    (hF : Erdos272.IsArithInterSet n F) (hcI : c ∈ Icc 1 n)
    (hc : ∀ S ∈ F, c ∈ S)
    (hcap : (F.filter (fun S => S.card ≤ 2)).card ≤ cap)
    (hG : G ⊆ F.filter (fun S => 4 ≤ S.card))
    (hP : P ⊆ linkPairs n c)
    (hforbid : ∀ q ∈ P, insert c q ∉ F)
    (hwitness : ∀ S ∈ G, ∃ q, IsWitnessPair S c q ∧ q ∉ P) :
    F.card + P.card ≤ cap + (n-1).choose 2 +
      ((F.filter (fun S => 4 ≤ S.card)) \ G).card := by
  classical
  let Sm := F.filter (fun S => S.card ≤ 2)
  let Tr := F.filter (fun S => S.card = 3)
  let Lg := F.filter (fun S => 4 ≤ S.card)
  have hSmF : Sm ⊆ F := Finset.filter_subset _ _
  have hTrF : Tr ⊆ F := Finset.filter_subset _ _
  have hLgF : Lg ⊆ F := Finset.filter_subset _ _
  have hGF : G ⊆ F := hG.trans hLgF
  have hSm : Sm.card ≤ cap := hcap
  let T := Tr.image (fun S => S.erase c)
  have hTinj : Set.InjOn (fun S : Finset ℕ => S.erase c) (Tr : Set (Finset ℕ)) := by
    intro S hS S' hS' heq
    change S.erase c = S'.erase c at heq
    have hcS := hc S (hTrF hS)
    have hcS' := hc S' (hTrF hS')
    rw [← Finset.insert_erase hcS,← Finset.insert_erase hcS',heq]
  have hTcard : T.card = Tr.card := Finset.card_image_of_injOn hTinj
  have hTU : T ⊆ linkPairs n c := by
    intro q hq
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hq
    have hSF := hTrF hS
    have hcard : S.card = 3 := (Finset.mem_filter.mp hS).2
    apply Finset.mem_powersetCard.mpr
    constructor
    · intro x hx
      obtain ⟨hxc,hxS⟩ := Finset.mem_erase.mp hx
      exact Finset.mem_erase.mpr ⟨hxc,Finset.mem_powerset.mp (hF.1 hSF) hxS⟩
    · rw [Finset.card_erase_of_mem (hc S hSF),hcard]
  have hw : ∀ S : {S // S ∈ G}, ∃ q, IsWitnessPair S.val c q ∧ q ∉ P :=
    fun S => hwitness S.val S.property
  choose w hwW hwP using hw
  let W : Finset (Finset ℕ) := (Finset.univ : Finset {S // S ∈ G}).image w
  have hwinj : Function.Injective w := by
    intro S S' heq
    apply Subtype.ext
    have hsub : w S ⊆ S'.val := by
      rw [heq]
      exact (hwW S').2.1.trans (Finset.erase_subset _ _)
    exact (witness_pair_private hF (hGF S.property) (hGF S'.property)
      (hc S.val (hGF S.property)) (hc S'.val (hGF S'.property)) (hwW S) hsub).symm
  have hWcard : W.card = G.card := by
    unfold W
    rw [Finset.card_image_of_injective _ hwinj]
    simp
  have hWU : W ⊆ linkPairs n c := by
    intro q hq
    obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hq
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_,(hwW S).1⟩
    intro x hx
    obtain ⟨hxc,hxS⟩ := Finset.mem_erase.mp ((hwW S).2.1 hx)
    exact Finset.mem_erase.mpr ⟨hxc,Finset.mem_powerset.mp (hF.1 (hGF S.property)) hxS⟩
  have hPT : Disjoint P T := by
    rw [Finset.disjoint_left]
    intro q hqP hqT
    obtain ⟨S,hS,heq⟩ := Finset.mem_image.mp hqT
    have hcS := hc S (hTrF hS)
    apply hforbid q hqP
    rw [← heq,Finset.insert_erase hcS]
    exact hTrF hS
  have hPW : Disjoint P W := by
    rw [Finset.disjoint_left]
    intro q hqP hqW
    obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hqW
    exact hwP S hqP
  have hTW : Disjoint T W := by
    rw [Finset.disjoint_left]
    intro q hqT hqW
    obtain ⟨S,hS,heq⟩ := Finset.mem_image.mp hqT
    obtain ⟨A,_,hAq⟩ := Finset.mem_image.mp hqW
    have hsub : w A ⊆ S := by
      rw [hAq,← heq]
      exact Finset.erase_subset _ _
    have hident := witness_pair_private hF (hGF A.property) (hTrF hS)
      (hc A.val (hGF A.property)) (hc S (hTrF hS)) (hwW A) hsub
    have hthree : S.card = 3 := (Finset.mem_filter.mp hS).2
    have hfour : 4 ≤ A.val.card := (Finset.mem_filter.mp (hG A.property)).2
    rw [hident] at hthree
    omega
  have hPTW : Disjoint (P∪T) W := by
    rw [Finset.disjoint_left]
    intro q hq hqW
    rcases Finset.mem_union.mp hq with hqP | hqT
    · exact Finset.disjoint_left.mp hPW hqP hqW
    · exact Finset.disjoint_left.mp hTW hqT hqW
  have hpool : P.card + Tr.card + G.card ≤ (n-1).choose 2 := by
    have hsub : P∪T∪W ⊆ linkPairs n c := Finset.union_subset (Finset.union_subset hP hTU) hWU
    have hh := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hPTW,Finset.card_union_of_disjoint hPT,
      hTcard,hWcard,linkPairs_card hcI] at hh
    exact hh
  have hSmTr : Disjoint Sm Tr := by
    rw [Finset.disjoint_left]
    intro S hS hT
    have h1 := (Finset.mem_filter.mp hS).2
    have h2 := (Finset.mem_filter.mp hT).2
    omega
  have hSTLg : Disjoint (Sm∪Tr) Lg := by
    rw [Finset.disjoint_left]
    intro S hS hL
    have hL' := (Finset.mem_filter.mp hL).2
    rcases Finset.mem_union.mp hS with hS | hS
    · have := (Finset.mem_filter.mp hS).2; omega
    · have := (Finset.mem_filter.mp hS).2; omega
  have hpart : F = Sm∪Tr∪Lg := by
    ext S
    simp only [Sm,Tr,Lg,Finset.mem_union,Finset.mem_filter]
    constructor
    · intro hS
      by_cases hsmall : S.card≤2
      · exact Or.inl (Or.inl ⟨hS,hsmall⟩)
      · by_cases hthree : S.card=3
        · exact Or.inl (Or.inr ⟨hS,hthree⟩)
        · exact Or.inr ⟨hS,by omega⟩
    · tauto
  have htotal : F.card = Sm.card+Tr.card+Lg.card := by
    rw [hpart,Finset.card_union_of_disjoint hSTLg,Finset.card_union_of_disjoint hSmTr]
  have hlarge : (Lg\G).card+G.card = Lg.card := Finset.card_sdiff_add_card_eq_card hG
  change F.card+P.card ≤ cap+(n-1).choose 2+(Lg\G).card
  omega


theorem centered_forbidden_budget {n c : ℕ} {F G P : Finset (Finset ℕ)}
    (hF : Erdos272.IsArithInterSet n F) (hcI : c ∈ Icc 1 n)
    (hc : ∀ S ∈ F, c ∈ S)
    (hG : G ⊆ F.filter (fun S => 4 ≤ S.card))
    (hP : P ⊆ linkPairs n c)
    (hforbid : ∀ q ∈ P, insert c q ∉ F)
    (hwitness : ∀ S ∈ G, ∃ q, IsWitnessPair S c q ∧ q ∉ P) :
    F.card + P.card ≤ n + (n-1).choose 2 +
      ((F.filter (fun S => 4 ≤ S.card)) \ G).card := by
  apply centered_forbidden_budget_cap hF hcI hc _ hG hP hforbid hwitness
  simpa using small_common_point_card_le
    (fun S hS=>Finset.mem_powerset.mp (hF.1 (Finset.mem_filter.mp hS).1))
    (fun S hS=>hc S (Finset.mem_filter.mp hS).1)
    (fun S hS=>(Finset.mem_filter.mp hS).2)

end Erdos272Eventual
