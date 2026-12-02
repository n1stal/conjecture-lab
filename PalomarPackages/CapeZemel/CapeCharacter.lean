module
public import CapeDemazure
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
namespace CapeZemel
noncomputable section
open Equiv BracketMatching
variable {n : ℕ}

def initial (m : ℕ) : Column n := Finset.univ.filter (fun i => i.val<m)

@[simp] theorem mem_initial (m : ℕ) (i : Fin n) : i∈initial (n:=n) m ↔ i.val<m := by
  simp [initial]

theorem initial_card {m : ℕ} (hm : m≤n) : (initial (n:=n) m).card=m := by
  unfold initial
  rw [Fin.card_filter_val_lt, Nat.min_eq_right hm]

theorem identity_prefix (m : ℕ) : wPrefix (Equiv.refl (Fin n)) m = initial m := by
  simp [wPrefix,initial]

theorem allowed_identity (U : Column n) :
    columnAllowed (Equiv.refl (Fin n)) U ↔ U=initial U.card := by
  constructor
  · intro h
    have hcn : U.card≤n := (Finset.card_le_univ U).trans_eq (Fintype.card_fin n)
    by_cases hz : U.card=0
    · simp [Finset.card_eq_zero.mp hz,initial]
    let t : Fin n := ⟨U.card-1,by omega⟩
    have hprefix : (initial (n:=n) U.card).filter (fun x => x≤t) = initial U.card := by
      apply Finset.filter_eq_self.mpr
      intro x hx; simp only [mem_initial] at hx
      change x.val ≤ U.card-1; omega
    have ht := h t
    rw [identity_prefix,hprefix,initial_card hcn] at ht
    have hU := Finset.eq_of_subset_of_card_le (Finset.filter_subset (fun x => x≤t) U) ht
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [← hU] at hx
      have hx' : x≤t := (Finset.mem_filter.mp hx).2
      simp only [mem_initial]
      change x.val≤U.card-1 at hx'; omega
    · rw [initial_card hcn]
  · intro h t
    rw [identity_prefix,← h]

theorem key_card {S D : Column n} {M : BracketMatching S}
    (hDS : Disjoint S D) :
    (keyShort D M).card=D.card+M.arcs.card ∧
    (keyLong D M).card=D.card+(S.card-M.arcs.card) := by
  have hR : Disjoint D M.rights := Finset.disjoint_of_subset_right M.rights_sub hDS.symm
  have hL : Disjoint D (S\M.lefts) := Finset.disjoint_of_subset_right Finset.sdiff_subset hDS.symm
  constructor
  · simp [keyShort,Finset.card_union_of_disjoint hR,M.rights_card]
  · simp [keyLong,Finset.card_union_of_disjoint hL,Finset.card_sdiff_of_subset M.lefts_sub,M.lefts_card]

theorem identity_admissible_empty {S D : Column n} {M : BracketMatching S}
    (k l : ℕ) (hkl : k≤l) (hDS : Disjoint S D)
    (hM : MatchAdmissible (Equiv.refl (Fin n)) S D k l M) :
    M.arcs=∅ ∧ D=initial k ∧ S∪D=initial l := by
  obtain ⟨h1,h2,h3,h4⟩ := hM
  have hc := key_card (M:=M) hDS
  have hs : keyShort D M = initial k := by
    rw [allowed_identity] at h3
    rwa [hc.1,h1] at h3
  have hl : keyLong D M = initial l := by
    rw [allowed_identity] at h4
    rwa [hc.2,h2] at h4
  have he : M.arcs=∅ := by
    by_contra hne
    obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hpr : p.2 ∈ keyShort D M :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p,hp,rfl⟩)
    rw [hs,mem_initial] at hpr
    have hpl : p.1 ∈ initial (n:=n) l := by
      simp only [mem_initial]
      have ho : p.1.val < p.2.val := M.ordered p hp
      omega
    rw [← hl] at hpl
    rcases Finset.mem_union.mp hpl with hD | hS
    · exact (Finset.disjoint_left.mp hDS) (M.endpoints p hp).1 hD
    · exact (Finset.mem_sdiff.mp hS).2 (Finset.mem_image.mpr ⟨p,hp,rfl⟩)
  have hL : M.lefts=∅ := by simp [lefts,he]
  have hR : M.rights=∅ := by simp [rights,he]
  exact ⟨he,by simpa [keyShort,hR] using hs,by simpa [keyLong,hL,Finset.union_comm] using hl⟩

theorem content_of_initial {η : Fin n → ℕ} (k l : ℕ) (hkl : k≤l)
    (hη : ∀ i, η i≤2)
    (hD : doubles η=initial k) (hS : singles η∪doubles η=initial l) :
    η = highestContent k l := by
  funext i
  unfold highestContent
  have hd : (η i=2) ↔ i.val<k := by
    rw [← mem_doubles,hD,mem_initial]
  have hs : (η i=1 ∨ η i=2) ↔ i.val<l := by
    rw [← mem_initial,← hS,Finset.mem_union,mem_singles,mem_doubles]
  by_cases hk : i.val<k
  · have hli : i.val<l := hk.trans_le hkl
    simp [hk,hli,hd.mpr hk]
  by_cases hl : i.val<l
  · have he : η i=1 := by
      rcases hs.mpr hl with h | h
      · exact h
      · exact False.elim (hk (hd.mp h))
    simp [hk,hl,he]
  · have he : η i=0 := by
      have hne2 : η i≠2 := fun h => hl (hs.mp (Or.inr h))
      have hne1 : η i≠1 := fun h => hl (hs.mp (Or.inl h))
      have h := hη i
      omega
    simp [hk,hl,he]

theorem highest_sets (k l : ℕ) (hkl : k≤l) :
    doubles (highestContent (n:=n) k l)=initial k ∧
    singles (highestContent (n:=n) k l)=(initial l)\(initial k) := by
  constructor
  · ext i; simp only [mem_doubles,mem_initial,highestContent]
    split_ifs <;> omega
  · ext i; simp only [mem_singles,Finset.mem_sdiff,mem_initial,highestContent]
    split_ifs <;> omega

theorem matchingCoeff_identity (k l : ℕ) (hkl : k≤l) (hl : l≤n)
    (η : Fin n → ℕ) (hη : ∀ i,η i≤2) :
    matchingCoeff (Equiv.refl (Fin n)) k l η =
      (if η=highestContent k l then 1 else 0) := by
  classical
  let S := singles η
  let D := doubles η
  let A := {M : BracketMatching S // MatchAdmissible (Equiv.refl (Fin n)) S D k l M}
  let : Fintype A := Fintype.ofFinite A
  have hDS : Disjoint S D := singles_disjoint_doubles η
  have he (M:A) : M.val.arcs=∅ ∧ η=highestContent k l := by
    obtain ⟨h1,h2,h3⟩ := identity_admissible_empty k l hkl hDS M.property
    exact ⟨h1,content_of_initial k l hkl hη h2 h3⟩
  unfold matchingCoeff matchingCount
  change (Nat.card A:ℤ) = _
  rw [Nat.card_eq_fintype_card]
  by_cases hE : η=highestContent k l
  · rw [ite_eq_left hE]
    have hD : D=initial k := by simpa [D,hE] using (highest_sets (n:=n) k l hkl).1
    have hS : S=(initial l)\(initial k) := by simpa [S,hE] using (highest_sets (n:=n) k l hkl).2
    have hsub : initial (n:=n) k ⊆ initial l := by
      intro x hx; simp only [mem_initial] at hx ⊢; omega
    have hcD : D.card=k := by rw [hD,initial_card (hkl.trans hl)]
    have hcS : S.card=l-k := by rw [hS,Finset.card_sdiff_of_subset hsub,initial_card hl,
      initial_card (hkl.trans hl)]
    let M := BracketMatching.empty S
    have hM : MatchAdmissible (Equiv.refl (Fin n)) S D k l M := by
      unfold MatchAdmissible
      have harc : M.arcs=∅ := rfl
      have hR : M.rights=∅ := by simp [rights,harc]
      have hL : M.lefts=∅ := by simp [lefts,harc]
      refine ⟨by simp [harc,hcD],by simp [harc,hcD,hcS,hkl],?_,?_⟩
      · rw [allowed_identity]
        simp [keyShort,hR,hD,initial_card (hkl.trans hl)]
      · rw [allowed_identity]
        have hun : D∪S=initial (n:=n) l := by
          rw [hD,hS,Finset.union_sdiff_of_subset hsub]
        simp [keyLong,hL,hun,initial_card hl]
    have hcard : Fintype.card A=1 := Fintype.card_eq_one_iff.mpr ⟨⟨M,hM⟩,fun N =>
      Subtype.ext (BracketMatching.ext_arcs ((he N).1.trans (show M.arcs=∅ from rfl).symm))⟩
    simp [hcard]
  · rw [ite_eq_right hE]
    have heA : IsEmpty A := ⟨fun M => hE (he M).2⟩
    let : IsEmpty A := heA
    simp

end
end CapeZemel
