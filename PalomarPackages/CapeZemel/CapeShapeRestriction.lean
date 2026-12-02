module
public import CapeRestrictedBasis
public import CapeCounts
@[expose] public section
open Finset
namespace CapeZemel
noncomputable section
variable {n:ℕ}
set_option linter.unusedSectionVars false

def shortOK (w:Equiv.Perm (Fin n)) (D:Column n) (k:ℕ) (B:Column n) : Prop :=
  ∀ t:Fin n,((wPrefix w k).filter (·≤t)).card ≤ (D.filter (·≤t)).card+(B.filter (·≤t)).card

def longOK (w:Equiv.Perm (Fin n)) (S D:Column n) (l:ℕ) (B:Column n) : Prop :=
  ∀ t:Fin n,((wPrefix w l).filter (·≤t)).card+(B.filter (·≤t)).card ≤
    (D.filter (·≤t)).card+(S.filter (·≤t)).card

instance (w:Equiv.Perm (Fin n)) (D:Column n) (k:ℕ) (B:Column n) : Decidable (shortOK w D k B) := Classical.propDecidable _
instance (w:Equiv.Perm (Fin n)) (S D:Column n) (l:ℕ) (B:Column n) : Decidable (longOK w S D l B) := Classical.propDecidable _

lemma shortOK_mono (w:Equiv.Perm (Fin n)) (D:Column n) (k:ℕ) (A B:Column n)
    (h:prefixLE A B) (ha:shortOK w D k A) : shortOK w D k B := by
  intro t
  have h1:=h t; have h2:=ha t
  omega
lemma longOK_mono (w:Equiv.Perm (Fin n)) (S D:Column n) (l:ℕ) (A B:Column n)
    (h:prefixLE A B) (hb:longOK w S D l B) : longOK w S D l A := by
  intro t
  have h1:=h t; have h2:=hb t
  omega

lemma card_prefix_union {D B:Column n} (h:Disjoint D B) (t:Fin n) :
    ((D∪B).filter (·≤t)).card=(D.filter (·≤t)).card+(B.filter (·≤t)).card := by
  rw [filter_union,card_union_of_disjoint]
  exact h.mono (filter_subset _ _) (filter_subset _ _)

lemma card_prefix_sdiff {S B:Column n} (h:B⊆S) (t:Fin n) :
    ((S\B).filter (·≤t)).card+(B.filter (·≤t)).card=(S.filter (·≤t)).card := by
  have he:(S\B).filter (·≤t)=(S.filter (·≤t))\(B.filter (·≤t)):=by
    ext x
    simp only [mem_filter,mem_sdiff]
    tauto
  rw [he,card_sdiff_of_subset (filter_subset_filter _ h)]
  have hh:=card_le_card (filter_subset_filter (fun x=>x≤t) h)
  omega

lemma shortOK_iff (w:Equiv.Perm (Fin n)) {S D B:Column n} (hSD:Disjoint D S)
    (hB:B⊆S) (k:ℕ) (hk:D.card+B.card=k) :
    shortOK w D k B ↔ columnAllowed w (D∪B) := by
  have hd:Disjoint D B:=hSD.mono_right hB
  unfold shortOK columnAllowed
  rw [card_union_of_disjoint hd,hk]
  simp only [card_prefix_union hd]

lemma longOK_iff (w:Equiv.Perm (Fin n)) {S D B:Column n} (hSD:Disjoint D S)
    (hB:B⊆S) (l:ℕ) (hl:D.card+(S.card-B.card)=l) :
    longOK w S D l B ↔ columnAllowed w (D∪(S\B)) := by
  have hd:Disjoint D (S\B):=hSD.mono_right sdiff_subset
  unfold longOK columnAllowed
  rw [card_union_of_disjoint hd,card_sdiff_of_subset hB,hl]
  simp only [card_prefix_union hd]
  constructor
  · intro h t
    have h1:=h t; have h2:=card_prefix_sdiff hB t
    omega
  · intro h t
    have h1:=h t; have h2:=card_prefix_sdiff hB t
    omega

def allowedLayer (w:Equiv.Perm (Fin n)) (S D:Column n) (r k l:ℕ) (B:Layer S r) : Prop :=
  shortOK w D k B.val ∧ longOK w S D l B.val
instance (w:Equiv.Perm (Fin n)) (S D:Column n) (r k l:ℕ) (B:Layer S r) :
    Decidable (allowedLayer w S D r k l B) := Classical.propDecidable _

def supportedLayer (w:Equiv.Perm (Fin n)) (S D:Column n) (r k l:ℕ) :
    Submodule ℚ (Layer S r→ℚ) :=
  Supported (shortOK w D k) ⊓ Supported (longOK w S D l)

lemma supportedLayer_iff (w:Equiv.Perm (Fin n)) (S D:Column n) (r k l:ℕ)
    (f:Layer S r→ℚ) :
    f∈supportedLayer w S D r k l ↔ ∀ B:Layer S r, ¬allowedLayer w S D r k l B → f B=0 := by
  constructor
  · intro hf B hB
    by_cases h:shortOK w D k B.val
    · exact hf.2 B (fun hb=>hB ⟨h,hb⟩)
    · exact hf.1 B h
  · intro h
    exact ⟨fun B hb=>h B (fun hh=>hb hh.1),fun B hb=>h B (fun hh=>hb hh.2)⟩

def matchingAdmissibleEquiv (w:Equiv.Perm (Fin n)) (S D:Column n) (r k l:ℕ)
    (hSD:Disjoint D S) (hk:D.card+r=k) (hl:D.card+(S.card-r)=l) :
    AdmissibleMatch S r (shortOK w D k) (longOK w S D l) ≃
      {M:BracketMatching S // MatchAdmissible w S D k l M} := by
  classical
  let f : AdmissibleMatch S r (shortOK w D k) (longOK w S D l)→
      {M:BracketMatching S // MatchAdmissible w S D k l M} := fun M=>
    ⟨M.val.val,by
      unfold MatchAdmissible
      have hR:=M.val.val.rights_card.trans M.val.property
      have hL:=M.val.val.lefts_card.trans M.val.property
      refine ⟨by rw [M.val.property,hk],by rw [M.val.property,hl],?_,?_⟩
      · exact (shortOK_iff w hSD M.val.val.rights_sub k (by rw [hR,hk])).mp M.property.1
      · exact (longOK_iff w hSD M.val.val.lefts_sub l (by rw [hL,hl])).mp M.property.2⟩
  apply Equiv.ofBijective f
  constructor
  · intro M N h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun X : {M:BracketMatching S // MatchAdmissible w S D k l M}=>X.val) h
  · intro N
    have hN:=N.property
    unfold MatchAdmissible at hN
    have hc:N.val.arcs.card=r:=by omega
    have hR:=N.val.rights_card.trans hc
    have hL:=N.val.lefts_card.trans hc
    let M:MatchingLayer S r:=⟨N.val,hc⟩
    have hs:shortOK w D k N.val.rights:=(shortOK_iff w hSD N.val.rights_sub k (by rw [hR,hk])).mpr hN.2.2.1
    have hl':longOK w S D l N.val.lefts:=(longOK_iff w hSD N.val.lefts_sub l (by rw [hL,hl])).mpr hN.2.2.2
    exact ⟨⟨M,hs,hl'⟩,rfl⟩

theorem matchingCount_finrank (w:Equiv.Perm (Fin n)) (S D:Column n) (r k l:ℕ)
    (hSD:Disjoint D S) (hk:D.card+r=k) (hl:D.card+(S.card-r)=l) (hr:2*r≤S.card) :
    matchingCount w S D k l = Module.finrank ℚ ↥(Harmonic S r ⊓ supportedLayer w S D r k l) := by
  unfold supportedLayer
  rw [restricted_finrank S r _ _ (shortOK_mono w D k) (longOK_mono w S D l) Fin.val (fun _ _ h=>h) hr]
  unfold matchingCount
  rw [←Nat.card_congr (matchingAdmissibleEquiv w S D r k l hSD hk hl),Nat.card_eq_fintype_card]

#print axioms matchingCount_finrank
end
end CapeZemel
