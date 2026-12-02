module
public import CapeHarmonicRank
public import Mathlib.Data.Finset.Max
@[expose] public section
open Finset
namespace CapeZemel
noncomputable section
variable {α:Type*} [DecidableEq α] [LinearOrder α]
set_option linter.unusedSectionVars false

def Ballot (S B:Finset α) : Prop :=
  ∀ t∈S, 2 * (B.filter (·≤t)).card ≤ (S.filter (·≤t)).card

instance (S B:Finset α) : Decidable (Ballot S B) := Classical.propDecidable _

def height (S B:Finset α) (t:α) : ℤ := 2*((B.filter (·≤t)).card:ℤ)-(S.filter (·≤t)).card

theorem ballot_iff_height (S B:Finset α) :
    Ballot S B ↔ ∀ t∈S,height S B t≤0 := by
  unfold Ballot height
  constructor <;> intro h t ht <;> have := h t ht <;> omega

def FirstHeight (S B:Finset α) (sgn:ℤ) (t:α) : Prop :=
  t∈S ∧ sgn*height S B t=1 ∧ ∀ u∈S,u<t → sgn*height S B u≤0

lemma prefix_step (S:Finset α) (t:α) :
    (S.filter (·≤t)).card=(S.filter (·<t)).card+(if t∈S then 1 else 0) := by
  by_cases ht:t∈S
  · have he:S.filter (·≤t)=insert t (S.filter (·<t)):=by
      ext a
      simp only [mem_filter,mem_insert]
      constructor
      · rintro ⟨ha,hle⟩
        rcases hle.eq_or_lt with h|h
        · exact Or.inl h
        · exact Or.inr ⟨ha,h⟩
      · rintro (rfl|⟨ha,hlt⟩)
        · exact ⟨ht,le_rfl⟩
        · exact ⟨ha,hlt.le⟩
    rw [he,card_insert_of_notMem (by simp),ite_eq_left ht]
  · have he:S.filter (·≤t)=S.filter (·<t):=by
      ext a
      simp only [mem_filter]
      constructor
      · rintro ⟨ha,hle⟩
        exact ⟨ha,lt_of_le_of_ne hle (fun h=>ht (h ▸ ha))⟩
      · rintro ⟨ha,hlt⟩
        exact ⟨ha,hlt.le⟩
    rw [he,ite_eq_right ht,add_zero]

lemma first_height_exists (S B:Finset α) (hBS:B⊆S)
    (sgn:ℤ) (hsgn:sgn=1 ∨ sgn= -1)
    (hex:∃ t∈S,0<sgn*height S B t) : ∃ t,FirstHeight S B sgn t := by
  classical
  let E:=S.filter (fun t=>0<sgn*height S B t)
  have hE:E.Nonempty:=by
    obtain ⟨t,ht,hp⟩:=hex
    exact ⟨t,mem_filter.mpr ⟨ht,hp⟩⟩
  let t:=E.min' hE
  have htE:t∈E:=min'_mem _ _
  have htS:t∈S:=(mem_filter.mp htE).1
  have htpos:= (mem_filter.mp htE).2
  have hprev (u:α) (hu:u∈S) (hlt:u<t) : sgn*height S B u≤0 := by
    by_contra h
    have huE:u∈E:=mem_filter.mpr ⟨hu,lt_of_not_ge h⟩
    exact (not_le_of_gt hlt) (min'_le _ _ huE)
  have hbefore:sgn*(2*((B.filter (·<t)).card:ℤ)-(S.filter (·<t)).card)≤0:=by
    by_cases hP:(S.filter (·<t)).Nonempty
    · let u:=(S.filter (·<t)).max' hP
      have hu:=max'_mem _ hP
      have huS:u∈S:=(mem_filter.mp hu).1
      have hut:u<t:=(mem_filter.mp hu).2
      have he (A:Finset α) (hA:A⊆S) : A.filter (·<t)=A.filter (·≤u):=by
        ext a
        simp only [mem_filter]
        constructor
        · rintro ⟨ha,hlt⟩
          exact ⟨ha,le_max' _ _ (mem_filter.mpr ⟨hA ha,hlt⟩)⟩
        · rintro ⟨ha,hle⟩
          exact ⟨ha,lt_of_le_of_lt hle hut⟩
      rw [he B hBS,he S Subset.rfl]
      exact hprev u huS hut
    · have h0:S.filter (·<t)=∅:=not_nonempty_iff_eq_empty.mp hP
      have h1:B.filter (·<t)=∅:=by
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        have hm:=mem_filter.mp ha
        have hs:a∈S.filter (·<t):=mem_filter.mpr ⟨hBS hm.1,hm.2⟩
        rw [h0] at hs
        simp at hs
      simp [h0,h1]
  have hS:=prefix_step S t
  have hB:=prefix_step B t
  rw [ite_eq_left htS] at hS
  refine ⟨t,htS,?_,hprev⟩
  unfold height at htpos ⊢
  rcases hsgn with rfl|rfl <;> by_cases htB:t∈B <;>
    simp [htB] at hB <;> omega

def flipPrefix (S B:Finset α) (t:α) : Finset α :=
  ((S.filter (·≤t))\B) ∪ B.filter (t<·)

lemma flip_subset (S B:Finset α) (t:α) (hBS:B⊆S) : flipPrefix S B t⊆S := by
  intro a ha
  rcases mem_union.mp ha with h|h
  · exact (mem_filter.mp (mem_sdiff.mp h).1).1
  · exact hBS (mem_filter.mp h).1

lemma flip_prefix (S B:Finset α) (t u:α) (hut:u≤t) :
    (flipPrefix S B t).filter (·≤u)=(S.filter (·≤u))\B := by
  ext a
  simp only [flipPrefix,mem_filter,mem_union,mem_sdiff]
  constructor
  · rintro ⟨(⟨⟨ha,_⟩,hn⟩|⟨_,hlt⟩),hle⟩
    · exact ⟨⟨ha,hle⟩,hn⟩
    · exact False.elim (not_lt_of_ge (hle.trans hut) hlt)
  · rintro ⟨⟨ha,hle⟩,hn⟩
    exact ⟨Or.inl ⟨⟨ha,hle.trans hut⟩,hn⟩,hle⟩

lemma prefix_diff_eq (S B:Finset α) (u:α) :
    (S.filter (·≤u))\B=(S.filter (·≤u))\(B.filter (·≤u)) := by
  ext a
  simp only [mem_sdiff,mem_filter]
  tauto

lemma flip_height (S B:Finset α) (t u:α) (hut:u≤t) (hBS:B⊆S) :
    height S (flipPrefix S B t) u= -height S B u := by
  unfold height
  rw [flip_prefix _ _ _ _ hut,prefix_diff_eq,card_sdiff_of_subset (filter_subset_filter _ hBS)]
  have hc:=card_le_card (filter_subset_filter (fun a=>a≤u) hBS)
  omega

lemma flip_card (S B:Finset α) (t:α) (hBS:B⊆S) :
    ((flipPrefix S B t).card:ℤ)=(B.card:ℤ)-height S B t := by
  have hd:Disjoint ((S.filter (·≤t))\B) (B.filter (t<·)):=by
    apply disjoint_left.mpr
    intro a ha hb
    exact (mem_sdiff.mp ha).2 (mem_filter.mp hb).1
  have hc:=card_filter_add_card_filter_not (s:=B) (p:=fun a=>a≤t)
  simp only [not_le] at hc
  unfold flipPrefix height
  rw [card_union_of_disjoint hd,prefix_diff_eq,card_sdiff_of_subset (filter_subset_filter _ hBS)]
  have hh:=card_le_card (filter_subset_filter (fun a=>a≤t) hBS)
  omega

lemma flip_invol (S B:Finset α) (t:α) (hBS:B⊆S) :
    flipPrefix S (flipPrefix S B t) t=B := by
  ext a
  by_cases ha:a∈S <;> by_cases hb:a∈B <;> by_cases hle:a≤t <;>
    simp [flipPrefix,ha,hb,hle,not_lt_of_ge,lt_of_not_ge] ; exact False.elim (ha (hBS hb))

lemma first_flip (S B:Finset α) (sgn:ℤ) (t:α) (hBS:B⊆S)
    (h:FirstHeight S B sgn t) : FirstHeight S (flipPrefix S B t) (-sgn) t := by
  refine ⟨h.1,?_,?_⟩
  · rw [flip_height _ _ _ _ le_rfl hBS,neg_mul_neg]
    exact h.2.1
  · intro u hu hut
    rw [flip_height _ _ _ _ hut.le hBS,neg_mul_neg]
    exact h.2.2 u hu hut

lemma first_unique (S B:Finset α) (sgn:ℤ) (t u:α)
    (ht:FirstHeight S B sgn t) (hu:FirstHeight S B sgn u) : t=u := by
  rcases lt_trichotomy t u with h|h|h
  · have hh:=hu.2.2 t ht.1 h
    have hp:=ht.2.1
    omega
  · exact h
  · have hh:=ht.2.2 u hu.1 h
    have hp:=hu.2.1
    omega

lemma first_negative_exists (S B:Finset α) (hBS:B⊆S) (hcard:2*B.card<S.card) :
    ∃ t,FirstHeight S B (-1) t := by
  have hS:S.Nonempty:=card_pos.mp (by omega)
  let t:=S.max' hS
  have ht:t∈S:=max'_mem _ _
  have hpre (A:Finset α) (hA:A⊆S) : A.filter (·≤t)=A:=by
    apply filter_eq_self.mpr
    intro a ha
    exact le_max' _ _ (hA ha)
  apply first_height_exists S B hBS (-1) (Or.inr rfl)
  refine ⟨t,ht,?_⟩
  unfold height
  rw [hpre B hBS,hpre S Subset.rfl]
  omega

lemma first_positive_exists (S B:Finset α) (hBS:B⊆S) (hb:¬ Ballot S B) :
    ∃ t,FirstHeight S B 1 t := by
  rw [ballot_iff_height] at hb
  push Not at hb
  apply first_height_exists S B hBS 1 (Or.inl rfl)
  simpa using hb

theorem ballot_card (S:Finset α) (r:ℕ) (hr:0<r) (hn:2*r≤S.card) :
    ((S.powersetCard r).filter (Ballot S)).card=S.card.choose r-S.card.choose (r-1) := by
  classical
  let Bad:Finset (Finset α):=(S.powersetCard r).filter (fun B=>¬Ballot S B)
  have hchoose (B:Finset α) (hB:B∈Bad) : ∃ t,FirstHeight S B 1 t := by
    exact first_positive_exists S B (mem_powersetCard.mp (mem_filter.mp hB).1).1 (mem_filter.mp hB).2
  let pivot : ∀ B:Finset α,B∈Bad→α:=fun B hB=>Classical.choose (hchoose B hB)
  have hp (B:Finset α) (hB:B∈Bad) : FirstHeight S B 1 (pivot B hB) := Classical.choose_spec (hchoose B hB)
  have hbc:Bad.card=(S.powersetCard (r-1)).card:=by
    apply card_bij (fun B hB=>flipPrefix S B (pivot B hB))
    · intro B hB
      have hm:=mem_powersetCard.mp (mem_filter.mp hB).1
      have hc:=flip_card S B (pivot B hB) hm.1
      have hs:height S B (pivot B hB)=1:=by simpa using (hp B hB).2.1
      rw [hs,hm.2] at hc
      exact mem_powersetCard.mpr ⟨flip_subset S B _ hm.1,by omega⟩
    · intro B hB C hC he
      have hBS: B⊆S:=(mem_powersetCard.mp (mem_filter.mp hB).1).1
      have hCS: C⊆S:=(mem_powersetCard.mp (mem_filter.mp hC).1).1
      have h1:=first_flip S B 1 (pivot B hB) hBS (hp B hB)
      have h2:=first_flip S C 1 (pivot C hC) hCS (hp C hC)
      rw [←he] at h2
      have hpiv:=first_unique _ _ _ _ _ h1 h2
      calc
        B=flipPrefix S (flipPrefix S B (pivot B hB)) (pivot B hB):=(flip_invol S B _ hBS).symm
        _=flipPrefix S (flipPrefix S C (pivot C hC)) (pivot C hC):=by rw [he,hpiv]
        _=C:=flip_invol S C _ hCS
    · intro C hC
      have hm:=mem_powersetCard.mp hC
      obtain ⟨t,ht⟩:=first_negative_exists S C hm.1 (by omega)
      let B:=flipPrefix S C t
      have hBS:=flip_subset S C t hm.1
      have hc:=flip_card S C t hm.1
      have htval:height S C t= -1:=by have hh:=ht.2.1; omega
      rw [htval,hm.2] at hc
      have hBcard:B.card=r:=by dsimp [B]; omega
      have h1:FirstHeight S B 1 t:=by simpa [B] using first_flip S C (-1) t hm.1 ht
      have hbad:¬Ballot S B:=by
        rw [ballot_iff_height]
        intro hall
        have hh:=hall t h1.1
        have hpos:=h1.2.1
        omega
      have hBmem:B∈Bad:=mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hBS,hBcard⟩,hbad⟩
      refine ⟨B,hBmem,?_⟩
      rw [first_unique _ _ _ _ _ (hp B hBmem) h1]
      exact flip_invol S C t hm.1
  have hc:=card_filter_add_card_filter_not (s:=S.powersetCard r) (p:=Ballot S)
  change _+Bad.card=_ at hc
  rw [hbc,card_powersetCard,card_powersetCard] at hc
  omega

theorem ballotCount (S:Finset α) (r:ℕ) (hn:2*r≤S.card) :
    ((S.powersetCard r).filter (Ballot S)).card=Module.finrank ℚ (Harmonic S r) := by
  classical
  by_cases hr:0<r
  · rw [ballot_card S r hr hn,finrank_harmonic S r hr hn]
  · have he:r=0:=by omega
    subst r
    rw [finrank_harmonic_zero,powersetCard_zero]
    have hb:Ballot S (∅:Finset α):=by intro t _; simp
    rw [filter_singleton,ite_eq_left hb,card_singleton]

#print axioms ballotCount
end
end CapeZemel
