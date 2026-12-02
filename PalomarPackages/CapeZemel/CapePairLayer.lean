module
public import CapeLayerEquiv
public import CapeDemazure
@[expose] public section
open Finset
namespace CapeZemel
noncomputable section
variable {n:ℕ}
set_option linter.unusedSectionVars false

lemma content_disjoint (η:Fin n→ℕ) : Disjoint (doubles η) (singles η) := by
  apply disjoint_left.mpr
  intro x hx hy
  rw [mem_doubles] at hx; rw [mem_singles] at hy
  omega

lemma weight_content {η:Fin n→ℕ} {U V:Column n} (hw:weight s(U,V)=η) :
    doubles η=U∩V ∧ singles η=(U\V)∪(V\U) := by
  constructor <;> ext x
  · rw [mem_doubles,←hw,weight_pair,mem_inter]
    by_cases hu:x∈U <;> by_cases hv:x∈V <;> simp [hu,hv]
  · rw [mem_singles,←hw,weight_pair,mem_union,mem_sdiff,mem_sdiff]
    by_cases hu:x∈U <;> by_cases hv:x∈V <;> simp [hu,hv]

lemma weight_column_decompose {η:Fin n→ℕ} {U V:Column n} (hw:weight s(U,V)=η) :
    U\doubles η⊆singles η ∧ doubles η∪(U\doubles η)=U ∧
      doubles η∪(singles η\(U\doubles η))=V := by
  obtain ⟨hd,hs⟩:=weight_content hw
  rw [hd,hs]
  refine ⟨?_,?_,?_⟩
  · intro x hx
    simp only [mem_sdiff,mem_inter,mem_union] at hx ⊢
    tauto
  · ext x; simp only [mem_union,mem_sdiff,mem_inter]; tauto
  · ext x; simp only [mem_union,mem_sdiff,mem_inter]; tauto

lemma pair_parameters {η:Fin n→ℕ} {U V:Column n} (hw:weight s(U,V)=η)
    (hk:U.card=k) (hl:V.card=l) :
    (doubles η).card≤k ∧
    (doubles η).card+(k-(doubles η).card)=k ∧
    (doubles η).card+((singles η).card-(k-(doubles η).card))=l ∧
    k-(doubles η).card≤(singles η).card := by
  obtain ⟨hs,hu,hv⟩:=weight_column_decompose hw
  let D:=doubles η
  let S:=singles η
  let B:=U\D
  have hd:D⊆U:=by change doubles η⊆U; rw [(weight_content hw).1]; exact inter_subset_left
  have hBD:Disjoint D B:=by
    apply disjoint_left.mpr
    intro a ha hb
    exact (mem_sdiff.mp hb).2 ha
  have hB:B.card=k-D.card:=by dsimp [B]; rw [card_sdiff_of_subset hd,hk]
  have hdc:=card_le_card hd
  have hsc:=card_le_card hs
  change D.card≤k ∧ D.card+(k-D.card)=k ∧ D.card+(S.card-(k-D.card))=l ∧ k-D.card≤S.card
  rw [←hB]
  refine ⟨by omega,?_,?_,hsc⟩
  · rw [←card_union_of_disjoint hBD,hu,hk]
  · have hDis:Disjoint D (S\B):=(content_disjoint η).mono_right sdiff_subset
    rw [←card_sdiff_of_subset hs,←card_union_of_disjoint hDis,hv,hl]

lemma constructed_weight {η:Fin n→ℕ} (hη:∀ i,η i≤2)
    (B:Column n) (hB:B⊆singles η) :
    weight s(doubles η∪B,doubles η∪(singles η\B))=η := by
  ext x
  rw [weight_pair]
  simp only [mem_union,mem_sdiff,mem_doubles,mem_singles]
  have hh:=hη x
  by_cases hb:x∈B
  · have he:= (mem_singles η x).mp (hB hb)
    simp [he,hb]
  · simp [hb]
    interval_cases η x <;> simp_all

def IsRep (S:Column n) (k l:ℕ) (B:Column n) : Prop :=
  k<l ∨ ∀ a∈S,(∀ x∈S,a≤x)→a∈B

instance (S:Column n) (k l:ℕ) (B:Column n) : Decidable (IsRep S k l B) := Classical.propDecidable _

lemma rep_empty (k l:ℕ) (B:Column n) : IsRep ∅ k l B := by
  right; simp
lemma rep_of_lt (S:Column n) (k l:ℕ) (B:Column n) (h:k<l) : IsRep S k l B := Or.inl h

lemma rep_iff_min {S:Column n} {k:ℕ} (hS:S.Nonempty) (B:Column n) :
    IsRep S k k B ↔ S.min' hS∈B := by
  unfold IsRep
  simp only [lt_irrefl,false_or]
  constructor
  · intro h
    exact h _ (min'_mem _ _) (fun x hx=>min'_le _ _ hx)
  · intro h a ha hmin
    have he:a=S.min' hS:=le_antisymm (hmin _ (min'_mem _ _)) (min'_le _ _ ha)
    rwa [he]

lemma rep_complement {S:Column n} {k:ℕ} (hS:S.Nonempty) (B:Column n) :
    IsRep S k k (S\B) ↔ ¬IsRep S k k B := by
  rw [rep_iff_min hS,rep_iff_min hS]
  simp [min'_mem S hS]

abbrev AllowedReps (w:Equiv.Perm (Fin n)) (S D:Column n) (r k l:ℕ) :=
  {B:Layer S r // allowedLayer w S D r k l B ∧ IsRep S k l B.val}
instance (w:Equiv.Perm (Fin n)) (S D:Column n) (r k l:ℕ) : Fintype (AllowedReps w S D r k l) := by
  classical
  unfold AllowedReps
  infer_instance

lemma allowedLayer_columns (w:Equiv.Perm (Fin n)) {S D:Column n} {r k l:ℕ}
    (hSD:Disjoint D S) (hk:D.card+r=k) (hl:D.card+(S.card-r)=l) (B:Layer S r) :
    allowedLayer w S D r k l B ↔ columnAllowed w (D∪B.val) ∧ columnAllowed w (D∪(S\B.val)) := by
  unfold allowedLayer
  rw [shortOK_iff w hSD (layer_sub B) _ (by rw [layer_card B,hk]),
      longOK_iff w hSD (layer_sub B) _ (by rw [layer_card B,hl])]

lemma allowedLayer_complement (w:Equiv.Perm (Fin n)) {S D:Column n} {r k:ℕ}
    (hSD:Disjoint D S) (hk:D.card+r=k) (hS:S.card=2*r) (B:Layer S r) :
    allowedLayer w S D r k k (complementLayer S r hS B) ↔ allowedLayer w S D r k k B := by
  have hl:D.card+(S.card-r)=k:=by omega
  rw [allowedLayer_columns w hSD hk hl,allowedLayer_columns w hSD hk hl]
  have he:S\(complementLayer S r hS B).val=B.val:=congrArg Subtype.val (complement_invol S r hS B)
  rw [he]
  change columnAllowed w (D∪(S\B.val)) ∧ columnAllowed w (D∪B.val) ↔ _
  tauto

def allowedRepPair (w:Equiv.Perm (Fin n)) (η:Fin n→ℕ) (r k l:ℕ)
    (hη:∀ i,η i≤2) (hk:(doubles η).card+r=k) (hl:(doubles η).card+((singles η).card-r)=l)
    (B:AllowedReps w (singles η) (doubles η) r k l) : ↥(allowedWeight w k l η) := by
  let S:=singles η
  let D:=doubles η
  let U:=D∪B.val.val
  let V:=D∪(S\B.val.val)
  have hSD:=content_disjoint η
  have hU:U.card=k:=by
    dsimp [U]
    rw [card_union_of_disjoint (hSD.mono_right (layer_sub B.val)),layer_card B.val,hk]
  have hV:V.card=l:=by
    dsimp [V]
    rw [card_union_of_disjoint (hSD.mono_right sdiff_subset),card_sdiff_of_subset (layer_sub B.val),layer_card B.val,hl]
  have hFull:s(U,V)∈fullPairs k l η:=by
    simp only [fullPairs,mem_filter,mem_univ,true_and]
    exact ⟨⟨U,V,rfl,hU,hV⟩,constructed_weight hη B.val.val (layer_sub B.val)⟩
  refine ⟨⟨s(U,V),hFull⟩,?_⟩
  simp only [allowedWeight,mem_filter,mem_univ,true_and]
  have ha:columnAllowed w U ∧ columnAllowed w V:=(allowedLayer_columns w hSD hk hl B.val).mp B.property.1
  intro T hT
  rw [Sym2.mem_iff] at hT
  rcases hT with rfl|rfl
  · exact ha.1
  · exact ha.2

lemma union_disjoint_cancel {D A B S:Column n} (hSD:Disjoint D S) (hA:A⊆S) (hB:B⊆S)
    (he:D∪A=D∪B) : A=B := by
  ext x
  by_cases hx:x∈D
  · have hn:x∉S:=(disjoint_left.mp hSD) hx
    simp [show x∉A from fun h=>hn (hA h),show x∉B from fun h=>hn (hB h)]
  · have hh:=congrArg (fun C:Column n=>x∈C) he
    simpa [hx] using hh

theorem allowedRepPair_injective (w:Equiv.Perm (Fin n)) (η:Fin n→ℕ) (r k l:ℕ)
    (hη:∀ i,η i≤2) (hk:(doubles η).card+r=k) (hl:(doubles η).card+((singles η).card-r)=l)
    ( _hkl:k≤l) : Function.Injective (allowedRepPair w η r k l hη hk hl) := by
  intro A B he
  let S:=singles η
  let D:=doubles η
  have hSD:=content_disjoint η
  have h:(s(D∪A.val.val,D∪(S\A.val.val)):Pair n)=s(D∪B.val.val,D∪(S\B.val.val)):=
    congrArg (fun P : ↥(allowedWeight w k l η)=>P.val.val) he
  rw [Sym2.eq_iff] at h
  apply Subtype.ext
  apply Subtype.ext
  rcases h with ⟨h1,_⟩|⟨h1,h2⟩
  · exact union_disjoint_cancel hSD (layer_sub A.val) (layer_sub B.val) h1
  · have hc: A.val.val=S\B.val.val:=union_disjoint_cancel hSD (layer_sub A.val) sdiff_subset h1
    have hcard:=congrArg Finset.card hc
    rw [layer_card A.val,card_sdiff_of_subset (layer_sub B.val),layer_card B.val] at hcard
    have heq:k=l:=by omega
    by_cases hS:S.Nonempty
    · have haRep:=A.property.2
      have hbRep:=B.property.2
      have ha:= haRep.resolve_left (by omega) (S.min' hS) (min'_mem _ _) (fun x hx=>min'_le _ _ hx)
      have hb:= hbRep.resolve_left (by omega) (S.min' hS) (min'_mem _ _) (fun x hx=>min'_le _ _ hx)
      rw [hc] at ha
      exact False.elim ((mem_sdiff.mp ha).2 hb)
    · have hs:S=∅:=not_nonempty_iff_eq_empty.mp hS
      have h1:A.val.val=∅:=by
        have hA:=layer_sub A.val
        change A.val.val⊆S at hA
        rw [hs] at hA
        exact subset_empty.mp hA
      have h2:B.val.val=∅:=by
        have hB:=layer_sub B.val
        change B.val.val⊆S at hB
        rw [hs] at hB
        exact subset_empty.mp hB
      exact h1.trans h2.symm

theorem allowedRepPair_surjective (w:Equiv.Perm (Fin n)) (η:Fin n→ℕ) (r k l:ℕ)
    (hη:∀ i,η i≤2) (hk:(doubles η).card+r=k) (hl:(doubles η).card+((singles η).card-r)=l)
    (hkl:k≤l) : Function.Surjective (allowedRepPair w η r k l hη hk hl) := by
  intro P
  let S:=singles η
  let D:=doubles η
  have hp:=P.val.property
  simp only [fullPairs,mem_filter,mem_univ,true_and] at hp
  obtain ⟨⟨U,V,hUV,hU,hV⟩,hw⟩:=hp
  rw [hUV] at hw
  have haP:=P.property
  simp only [allowedWeight,mem_filter,mem_univ,true_and] at haP
  rw [hUV] at haP
  have hUok:=haP U (by simp)
  have hVok:=haP V (by simp)
  have build (U V:Column n) (hU:U.card=k) (_hV:V.card=l)
      (hw:weight s(U,V)=η) (hUok:columnAllowed w U) (hVok:columnAllowed w V)
      (hUV:P.val.val=s(U,V)) (hrep:IsRep S k l (U\D)) :
      ∃ B:AllowedReps w S D r k l,allowedRepPair w η r k l hη hk hl B=P := by
    obtain ⟨hsub,hu,hv⟩:=weight_column_decompose hw
    have hd:D⊆U:=by change doubles η⊆U; rw [(weight_content hw).1]; exact inter_subset_left
    have hcard:(U\D).card=r:=by rw [card_sdiff_of_subset hd,hU]; change k-(doubles η).card=r; omega
    let B:Layer S r:=mkLayer hsub hcard
    have hallow:allowedLayer w S D r k l B:=by
      rw [allowedLayer_columns w (content_disjoint η) hk hl]
      change columnAllowed w (D∪(U\D)) ∧ columnAllowed w (D∪(S\(U\D)))
      rw [hu,hv]
      exact ⟨hUok,hVok⟩
    refine ⟨⟨B,hallow,hrep⟩,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change (s(D∪(U\D),D∪(S\(U\D))):Pair n)=P.val.val
    rw [hu,hv,←hUV]
  by_cases hrep:IsRep S k l (U\D)
  · exact build U V hU hV hw hUok hVok hUV hrep
  · have he:k=l:=by by_contra hn; exact hrep (Or.inl (lt_of_le_of_ne hkl hn))
    have hS:S.Nonempty:=by
      by_contra hn
      have hz:S=∅:=not_nonempty_iff_eq_empty.mp hn
      rw [hz] at hrep
      exact hrep (rep_empty _ _ _)
    have hw':weight s(V,U)=η:=by rw [Sym2.eq_swap,hw]
    have hrep':IsRep S k l (V\D):=by
      right
      intro a ha ham
      have hnot:a∉U\D:=by
        intro hx
        apply hrep
        right
        intro b hb hbm
        have heq:a=b:=le_antisymm (ham b hb) (hbm a ha)
        rwa [←heq]
      have haS:=ha
      change a∈singles η at haS
      rw [(weight_content hw).2] at haS
      have had:a∉D:=fun hd=>(disjoint_left.mp (content_disjoint η)) hd ha
      rcases mem_union.mp haS with h1|h2
      · exact False.elim (hnot (mem_sdiff.mpr ⟨(mem_sdiff.mp h1).1,had⟩))
      · exact mem_sdiff.mpr ⟨(mem_sdiff.mp h2).1,had⟩
    exact build V U (hV.trans he.symm) (hU.trans he) hw' hVok hUok (hUV.trans Sym2.eq_swap) hrep'

theorem allowedWeight_eq_reps (w:Equiv.Perm (Fin n)) (η:Fin n→ℕ) (r k l:ℕ)
    (hη:∀ i,η i≤2) (hk:(doubles η).card+r=k) (hl:(doubles η).card+((singles η).card-r)=l)
    (hkl:k≤l) :
    (allowedWeight w k l η).card=Fintype.card (AllowedReps w (singles η) (doubles η) r k l) := by
  classical
  have e:=Equiv.ofBijective (allowedRepPair w η r k l hη hk hl)
    ⟨allowedRepPair_injective w η r k l hη hk hl hkl,allowedRepPair_surjective w η r k l hη hk hl hkl⟩
  rw [Fintype.card_congr e,Fintype.card_coe]

#print axioms allowedWeight_eq_reps
end
end CapeZemel
