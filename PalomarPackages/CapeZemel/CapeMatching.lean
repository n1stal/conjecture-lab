module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace CapeZemel
noncomputable section
variable {α : Type*} [DecidableEq α] [LinearOrder α]

/-- Noncrossing bracket matching, with no singleton inside an arc. -/
structure BracketMatching (S : Finset α) where
  arcs : Finset (α × α)
  endpoints : ∀ p ∈ arcs, p.1 ∈ S ∧ p.2 ∈ S
  ordered : ∀ p ∈ arcs, p.1 < p.2
  disjoint : ∀ p ∈ arcs, ∀ q ∈ arcs, p ≠ q →
    p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2
  noCross : ∀ p ∈ arcs, ∀ q ∈ arcs, ¬ (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2)
  interior : ∀ p ∈ arcs, ∀ z ∈ S, p.1 < z → z < p.2 →
    ∃ q ∈ arcs, z = q.1 ∨ z = q.2

namespace BracketMatching
variable {S : Finset α}

def lefts (M : BracketMatching S) : Finset α := M.arcs.image Prod.fst
def rights (M : BracketMatching S) : Finset α := M.arcs.image Prod.snd

theorem lefts_sub (M : BracketMatching S) : M.lefts ⊆ S := by
  intro a ha
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
  exact (M.endpoints p hp).1

theorem rights_sub (M : BracketMatching S) : M.rights ⊆ S := by
  intro a ha
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
  exact (M.endpoints p hp).2

theorem lefts_card (M : BracketMatching S) : M.lefts.card = M.arcs.card := by
  apply Finset.card_image_of_injOn
  intro p hp q hq he
  by_contra hne
  exact (M.disjoint p hp q hq hne).1 he

theorem rights_card (M : BracketMatching S) : M.rights.card = M.arcs.card := by
  apply Finset.card_image_of_injOn
  intro p hp q hq he
  by_contra hne
  exact (M.disjoint p hp q hq hne).2.2.2 he

theorem lefts_disjoint_rights (M : BracketMatching S) : Disjoint M.lefts M.rights := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨p,hp,hpx⟩ := Finset.mem_image.mp hx
  obtain ⟨q,hq,hqx⟩ := Finset.mem_image.mp hy
  by_cases he : p = q
  · subst q
    exact (ne_of_lt (M.ordered p hp)) (hpx.trans hqx.symm)
  · exact (M.disjoint p hp q hq he).2.1 (hpx.trans hqx.symm)

omit [DecidableEq α] in
@[ext] theorem ext_arcs {M N : BracketMatching S} (h : M.arcs = N.arcs) : M = N := by
  cases M; cases N; cases h; rfl

/-- If an arc ending at b differs between two matchings with equal right
endpoints, one obtains a differing smaller right endpoint. -/
theorem differing_smaller (M N : BracketMatching S) (hR : M.rights = N.rights)
    {a a' b : α} (hp : (a,b) ∈ M.arcs) (hq : (a',b) ∈ N.arcs)
    (haa : a < a') :
    ∃ c < b, ∃ d e : α, (d,c) ∈ M.arcs ∧ (e,c) ∈ N.arcs ∧ d ≠ e := by
  have hab := M.ordered (a,b) hp
  have ha'b := N.ordered (a',b) hq
  have ha'S := (N.endpoints (a',b) hq).1
  have hnot : a' ∉ M.rights := by
    rw [hR]
    exact fun h => (Finset.disjoint_left.mp N.lefts_disjoint_rights)
      (Finset.mem_image.mpr ⟨(a',b),hq,rfl⟩) h
  obtain ⟨r,hr,hra⟩ := M.interior (a,b) hp a' ha'S haa ha'b
  have hrl : r.1 = a' := by
    rcases hra with h | h
    · exact h.symm
    · exfalso; exact hnot (Finset.mem_image.mpr ⟨r,hr,h.symm⟩)
  have hrc : r.2 < b := by
    have hrs := M.ordered r hr
    have hn : (a,b) ≠ r := by
      intro he; have := congrArg Prod.fst he; simp at this; exact (ne_of_lt haa) (this.trans hrl)
    have hnb := (M.disjoint (a,b) hp r hr hn).2.2.2
    by_contra h
    have hgt : b < r.2 := lt_of_le_of_ne (le_of_not_gt h) hnb
    exact M.noCross (a,b) hp r hr ⟨by simpa [hrl] using haa,by simpa [hrl] using ha'b,hgt⟩
  have hcR : r.2 ∈ N.rights := by
    rw [← hR]
    exact Finset.mem_image.mpr ⟨r,hr,rfl⟩
  obtain ⟨q,hq',hq2⟩ := Finset.mem_image.mp hcR
  have hne : r.1 ≠ q.1 := by
    intro he
    have hqq : (a',b) ≠ q := by
      intro h; have ht := congrArg Prod.snd h; simp at ht
      exact (ne_of_lt hrc) (hq2.symm.trans ht.symm)
    exact (N.disjoint (a',b) hq q hq' hqq).1 (hrl.symm.trans he)
  refine ⟨r.2,hrc,r.1,q.1,?_,?_,hne⟩
  · simpa using hr
  · have he : (q.1,r.2) = q := Prod.ext rfl hq2.symm
    rwa [he]

/-- Canonical matching uniquely determined by its right endpoints. -/
theorem rights_injective (M N : BracketMatching S) (hR : M.rights = N.rights) : M = N := by
  classical
  by_contra hMN
  let D := (M.rights).filter (fun b => ∃ a a' : α, (a,b) ∈ M.arcs ∧
    (a',b) ∈ N.arcs ∧ a ≠ a')
  have hD : D.Nonempty := by
    by_contra h
    have hD0 : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    apply hMN
    apply ext_arcs
    ext p
    constructor <;> intro hp
    · have hpr : p.2 ∈ N.rights := by
        rw [← hR]; exact Finset.mem_image.mpr ⟨p,hp,rfl⟩
      obtain ⟨q,hq,hqr⟩ := Finset.mem_image.mp hpr
      have hleft : p.1 = q.1 := by
        by_contra he
        have hh : p.2 ∈ D := by
          simp only [D,Finset.mem_filter]
          exact ⟨Finset.mem_image.mpr ⟨p,hp,rfl⟩,p.1,q.1,by simpa using hp,
            by have he : (q.1,p.2) = q := Prod.ext rfl hqr.symm; rwa [he],he⟩
        simp [hD0] at hh
      have : p = q := Prod.ext hleft hqr.symm
      rwa [this]
    · have hpr : p.2 ∈ M.rights := by
        rw [hR]; exact Finset.mem_image.mpr ⟨p,hp,rfl⟩
      obtain ⟨q,hq,hqr⟩ := Finset.mem_image.mp hpr
      have hleft : q.1 = p.1 := by
        by_contra he
        have hh : p.2 ∈ D := by
          simp only [D,Finset.mem_filter]
          exact ⟨Finset.mem_image.mpr ⟨q,hq,hqr⟩,q.1,p.1,by have he : (q.1,p.2) = q := Prod.ext rfl hqr.symm; rwa [he],
            by simpa using hp,he⟩
        simp [hD0] at hh
      have : q = p := Prod.ext hleft hqr
      rwa [← this]
  let b := D.min' hD
  have hb : b ∈ D := Finset.min'_mem _ _
  obtain ⟨_,a,a',hp,hq,hne⟩ : b ∈ M.rights ∧ ∃ a a', (a,b) ∈ M.arcs ∧
      (a',b) ∈ N.arcs ∧ a ≠ a' := Finset.mem_filter.mp hb
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c,hc,d,e,hd,he,hne'⟩ := differing_smaller M N hR hp hq hlt
    have hcd : c ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(d,c),hd,rfl⟩,
      ⟨d,e,hd,he,hne'⟩⟩
    exact (not_lt_of_ge (Finset.min'_le _ c hcd)) hc
  · obtain ⟨c,hc,d,e,hd,he,hne'⟩ := differing_smaller N M hR.symm hq hp hgt
    have hcd : c ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(e,c),he,rfl⟩,
      ⟨e,d,he,hd,hne'.symm⟩⟩
    exact (not_lt_of_ge (Finset.min'_le _ c hcd)) hc


/-- Reversing the line and every arc preserves the matching conditions. -/
def dual (M : BracketMatching S) : BracketMatching (α := αᵒᵈ) S where
  arcs := M.arcs.image Prod.swap
  endpoints := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨(M.endpoints q hq).2,(M.endpoints q hq).1⟩
  ordered := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact M.ordered q hq
  disjoint := by
    intro p hp q hq hne
    obtain ⟨p',hp',rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q',hq',rfl⟩ := Finset.mem_image.mp hq
    have hh : p' ≠ q' := fun h => hne (congrArg Prod.swap h)
    obtain ⟨h1,h2,h3,h4⟩ := M.disjoint p' hp' q' hq' hh
    exact ⟨h4,h3,h2,h1⟩
  noCross := by
    intro p hp q hq h
    obtain ⟨p',hp',rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q',hq',rfl⟩ := Finset.mem_image.mp hq
    exact M.noCross q' hq' p' hp' ⟨h.2.2,h.2.1,h.1⟩
  interior := by
    intro p hp z hz h1 h2
    obtain ⟨p',hp',rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q,hq,hzq⟩ := M.interior p' hp' z hz h2 h1
    exact ⟨q.swap,Finset.mem_image.mpr ⟨q,hq,rfl⟩,hzq.symm⟩

theorem dual_rights (M : BracketMatching S) : M.dual.rights = M.lefts := by
  change (M.arcs.image Prod.swap).image Prod.snd = M.arcs.image Prod.fst
  rw [Finset.image_image]
  rfl

theorem dual_injective (M N : BracketMatching S) (h : M.dual = N.dual) : M = N := by
  apply ext_arcs
  have ha := congrArg BracketMatching.arcs h
  change M.arcs.image Prod.swap = N.arcs.image Prod.swap at ha
  have hh := congrArg (Finset.image Prod.swap) ha
  simpa [Finset.image_image, Function.comp_def] using hh

/-- The matched opening endpoints also uniquely determine the entire
matching, by reversing the order. -/
theorem lefts_injective (M N : BracketMatching S) (hL : M.lefts = N.lefts) : M = N := by
  apply dual_injective
  apply rights_injective
  rw [dual_rights, dual_rights, hL]

/-- Add an arc between consecutive singleton labels, leaving all old
matching arcs unchanged. -/
def addAdjacent {a b : α} (ha : a ∈ S) (hb : b ∈ S) (hab : a < b)
    (hgap : ∀ z ∈ S, ¬ (a < z ∧ z < b))
    (M : BracketMatching (S.erase a |>.erase b)) : BracketMatching S where
  arcs := insert (a,b) M.arcs
  endpoints := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨ha,hb⟩
    · obtain ⟨h1,h2⟩ := M.endpoints p hp
      exact ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1),
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2)⟩
  ordered := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hab
    · exact M.ordered p hp
  disjoint := by
    intro p hp q hq hne
    rcases Finset.mem_insert.mp hp with rfl | hp <;>
      rcases Finset.mem_insert.mp hq with rfl | hq
    · exact False.elim (hne rfl)
    · have h := M.endpoints q hq
      simp only [Finset.mem_erase] at h
      exact ⟨h.1.2.1.symm,h.2.2.1.symm,h.1.1.symm,h.2.1.symm⟩
    · have h := M.endpoints p hp
      simp only [Finset.mem_erase] at h
      exact ⟨h.1.2.1,h.1.1,h.2.2.1,h.2.1⟩
    · exact M.disjoint p hp q hq hne
  noCross := by
    intro p hp q hq hc
    rcases Finset.mem_insert.mp hp with rfl | hp <;>
      rcases Finset.mem_insert.mp hq with rfl | hq
    · exact lt_irrefl _ hc.1
    · exact hgap q.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
        (M.endpoints q hq).1)) ⟨hc.1,hc.2.1⟩
    · exact hgap p.2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
        (M.endpoints p hp).2)) ⟨hc.2.1,hc.2.2⟩
    · exact M.noCross p hp q hq hc
  interior := by
    intro p hp z hz h1 h2
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact False.elim (hgap z hz ⟨h1,h2⟩)
    · by_cases hza : z = a
      · exact ⟨(a,b),Finset.mem_insert_self _ _,Or.inl hza⟩
      by_cases hzb : z = b
      · exact ⟨(a,b),Finset.mem_insert_self _ _,Or.inr hzb⟩
      have hz' : z ∈ (S.erase a).erase b := by simp [hza,hzb,hz]
      obtain ⟨q,hq,hzq⟩ := M.interior p hp z hz' h1 h2
      exact ⟨q,Finset.mem_insert_of_mem hq,hzq⟩

@[simp] theorem addAdjacent_rights {a b : α} (ha : a ∈ S) (hb : b ∈ S) (hab : a < b)
    (hgap : ∀ z ∈ S, ¬ (a < z ∧ z < b))
    (M : BracketMatching (S.erase a |>.erase b)) :
    (addAdjacent ha hb hab hgap M).rights = insert b M.rights := by
  simp [rights,addAdjacent]

@[simp] theorem addAdjacent_lefts {a b : α} (ha : a ∈ S) (hb : b ∈ S) (hab : a < b)
    (hgap : ∀ z ∈ S, ¬ (a < z ∧ z < b))
    (M : BracketMatching (S.erase a |>.erase b)) :
    (addAdjacent ha hb hab hgap M).lefts = insert a M.lefts := by
  simp [lefts,addAdjacent]


def BracketBallot (S B : Finset α) : Prop :=
  ∀ t ∈ S, 2 * (B.filter (fun x => x ≤ t)).card ≤
    (S.filter (fun x => x ≤ t)).card

theorem rights_ballot (M : BracketMatching S) : BracketBallot S M.rights := by
  intro t _
  let P := M.arcs.filter (fun p => p.2 ≤ t)
  have hr : P.image Prod.snd = M.rights.filter (fun x => x ≤ t) := by
    ext x; simp only [P,rights,Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨p,⟨hp,hpt⟩,rfl⟩
      exact ⟨⟨p,hp,rfl⟩,hpt⟩
    · rintro ⟨⟨p,hp,rfl⟩,hpt⟩
      exact ⟨p,⟨hp,hpt⟩,rfl⟩
  have hL : (P.image Prod.fst).card = P.card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq he
    by_contra hne
    exact (M.disjoint p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hne).1 he
  have hR : (P.image Prod.snd).card = P.card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq he
    by_contra hne
    exact (M.disjoint p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hne).2.2.2 he
  have hdis : Disjoint (P.image Prod.fst) (P.image Prod.snd) := by
    apply Finset.disjoint_of_subset_left
      (Finset.image_subset_image (Finset.filter_subset _ _))
    exact Finset.disjoint_of_subset_right
      (Finset.image_subset_image (Finset.filter_subset _ _)) M.lefts_disjoint_rights
  have hsub : P.image Prod.fst ∪ P.image Prod.snd ⊆ S.filter (fun x => x ≤ t) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hp',hpt⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨(M.endpoints p hp').1,(M.ordered p hp').le.trans hpt⟩
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hp',hpt⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨(M.endpoints p hp').2,hpt⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis,hL,hR] at h
  rw [← hr,hR]
  omega

def empty (S : Finset α) : BracketMatching S where
  arcs := ∅
  endpoints := by simp
  ordered := by simp
  disjoint := by simp
  noCross := by simp
  interior := by simp

/-- Every ballot closing set has a canonical bracket matching. -/
theorem exists_rights (S B : Finset α) (hBS : B ⊆ S)
    (hbal : BracketBallot S B) : ∃ M : BracketMatching S, M.rights = B := by
  classical
  by_cases hB : B.Nonempty
  · let b := B.min' hB
    have hb : b ∈ B := Finset.min'_mem _ _
    have hbS : b ∈ S := hBS hb
    have hprefix : 2 ≤ (S.filter (fun x => x ≤ b)).card := by
      have h := hbal b hbS
      have hpos : 1 ≤ (B.filter (fun x => x ≤ b)).card := Finset.card_pos.mpr
        ⟨b,Finset.mem_filter.mpr ⟨hb,le_rfl⟩⟩
      omega
    have hpred : (S.filter (fun x => x < b)).Nonempty := by
      by_contra h
      have he : S.filter (fun x => x ≤ b) = {b} := by
        ext x
        simp only [Finset.mem_filter,Finset.mem_singleton]
        constructor
        · rintro ⟨hx,hxb⟩
          by_contra hne
          exact h ⟨x,Finset.mem_filter.mpr ⟨hx,lt_of_le_of_ne hxb hne⟩⟩
        · rintro rfl; exact ⟨hbS,le_rfl⟩
      rw [he,Finset.card_singleton] at hprefix
      omega
    let a := (S.filter (fun x => x < b)).max' hpred
    have ha' : a ∈ S.filter (fun x => x < b) := Finset.max'_mem _ _
    have ha : a ∈ S := (Finset.mem_filter.mp ha').1
    have hab : a < b := (Finset.mem_filter.mp ha').2
    have haB : a ∉ B := fun h => (not_lt_of_ge (Finset.min'_le _ _ h)) hab
    have hgap : ∀ z ∈ S, ¬ (a < z ∧ z < b) := by
      intro z hz h
      have hz' : z ∈ S.filter (fun x => x < b) := Finset.mem_filter.mpr ⟨hz,h.2⟩
      exact (not_lt_of_ge (Finset.le_max' _ _ hz')) h.1
    let S' := (S.erase a).erase b
    let B' := B.erase b
    have hB'S' : B' ⊆ S' := by
      intro x hx
      have h := Finset.mem_erase.mp hx
      exact Finset.mem_erase.mpr ⟨h.1,Finset.mem_erase.mpr
        ⟨by intro he; subst x; exact haB h.2,hBS h.2⟩⟩
    have hbal' : BracketBallot S' B' := by
      intro t ht
      have ht' := Finset.mem_erase.mp ht
      have hta := Finset.mem_erase.mp ht'.2
      have hn := hbal t hta.2
      by_cases hta' : t < a
      · have htb : t < b := hta'.trans hab
        have h1 : B'.filter (fun x => x ≤ t) = B.filter (fun x => x ≤ t) := by
          ext x; simp only [B',Finset.mem_filter,Finset.mem_erase]
          constructor
          · rintro ⟨⟨_,hx⟩,hxt⟩; exact ⟨hx,hxt⟩
          · rintro ⟨hx,hxt⟩
            exact ⟨⟨by intro h; subst x; exact (not_le_of_gt htb) hxt,hx⟩,hxt⟩
        have h2 : S'.filter (fun x => x ≤ t) = S.filter (fun x => x ≤ t) := by
          ext x; simp only [S',Finset.mem_filter,Finset.mem_erase]
          constructor
          · rintro ⟨⟨_,_,hx⟩,hxt⟩; exact ⟨hx,hxt⟩
          · rintro ⟨hx,hxt⟩
            exact ⟨⟨by intro h; subst x; exact (not_le_of_gt htb) hxt,
              by intro h; subst x; exact (not_le_of_gt hta') hxt,hx⟩,hxt⟩
        rwa [h1,h2]
      · have hat : a < t := lt_of_le_of_ne (le_of_not_gt hta') hta.1.symm
        have hbt : b < t := by
          by_contra h
          have htb : t < b := lt_of_le_of_ne (le_of_not_gt h) ht'.1
          exact hgap t hta.2 ⟨hat,htb⟩
        have h1 : B'.filter (fun x => x ≤ t) = (B.filter (fun x => x ≤ t)).erase b := by
          ext x; simp [B',and_assoc]
        have h2 : S'.filter (fun x => x ≤ t) =
            ((S.filter (fun x => x ≤ t)).erase a).erase b := by
          ext x; simp [S',and_assoc,and_left_comm]
        have hmb : b ∈ B.filter (fun x => x ≤ t) := Finset.mem_filter.mpr ⟨hb,hbt.le⟩
        have hma : a ∈ S.filter (fun x => x ≤ t) := Finset.mem_filter.mpr ⟨ha,hat.le⟩
        have hmsb : b ∈ (S.filter (fun x => x ≤ t)).erase a := Finset.mem_erase.mpr
          ⟨(ne_of_lt hab).symm,Finset.mem_filter.mpr ⟨hbS,hbt.le⟩⟩
        rw [h1,h2,Finset.card_erase_of_mem hmb,Finset.card_erase_of_mem hmsb,
          Finset.card_erase_of_mem hma]
        omega
    obtain ⟨M,hM⟩ := exists_rights S' B' hB'S' hbal'
    refine ⟨addAdjacent ha hbS hab hgap M,?_⟩
    rw [addAdjacent_rights,hM,Finset.insert_erase hb]
  · have he : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    exact ⟨empty S, by simp [empty,rights,he]⟩
termination_by S.card
decreasing_by
  have h1 : S'.card < S.card := by
    have hs : S' ⊆ S.erase a := Finset.erase_subset _ _
    exact (Finset.card_le_card hs).trans_lt (Finset.card_erase_lt_of_mem ha)
  exact h1

end BracketMatching
end
end CapeZemel
