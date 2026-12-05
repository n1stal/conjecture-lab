module
public import FSSDiameterFinsets

@[expose] public section
namespace FSS1986.DiameterProof

open Finset
open scoped Classical BigOperators
variable {α : Type*} [DecidableEq α]

/-- Elementary cardinality-preserving ij-shift towards z. -/
def rankTarget (i z : α) (A : Finset α) : Finset α := insert z (A.erase i)

def rankMoves (i z : α) (F : Finset (Finset α)) (A : Finset α) : Prop :=
  i∈A ∧ z∉A ∧ rankTarget i z A∉F

noncomputable def rankMap (i z : α) (F : Finset (Finset α)) (A : Finset α) : Finset α :=
  if rankMoves i z F A then rankTarget i z A else A

noncomputable def rankShift (i z : α) (F : Finset (Finset α)) : Finset (Finset α) :=
  F.image (rankMap i z F)

theorem rankTarget_inverse {i z : α} {A : Finset α}
    (hi:i∈A) (hz:z∉A) :
    rankTarget z i (rankTarget i z A)=A := by
  rw [rankTarget,rankTarget,erase_insert (fun h=>hz (mem_erase.mp h).2),insert_erase hi]

theorem rankMap_inj (i z : α) (F : Finset (Finset α)) :
    Set.InjOn (rankMap i z F) F := by
  classical
  intro A hA B hB he
  by_cases ha:rankMoves i z F A <;> by_cases hb:rankMoves i z F B
  · rw [rankMap,ite_eq_left ha,rankMap,ite_eq_left hb] at he
    have h := congrArg (rankTarget z i) he
    rwa [rankTarget_inverse ha.1 ha.2.1,rankTarget_inverse hb.1 hb.2.1] at h
  · rw [rankMap,ite_eq_left ha,rankMap,ite_eq_right hb] at he
    exact (ha.2.2 (he ▸ hB)).elim
  · rw [rankMap,ite_eq_right ha,rankMap,ite_eq_left hb] at he
    exact (hb.2.2 (he ▸ hA)).elim
  · rwa [rankMap,ite_eq_right ha,rankMap,ite_eq_right hb] at he

theorem rankShift_card (i z : α) (F : Finset (Finset α)) :
    (rankShift i z F).card=F.card := card_image_of_injOn (rankMap_inj i z F)

theorem rankMap_card (i z : α) (F : Finset (Finset α)) (A:Finset α) :
    (rankMap i z F A).card=A.card := by
  classical
  by_cases h:rankMoves i z F A
  · rw [rankMap,ite_eq_left h,rankTarget,
      card_insert_of_notMem (fun hh=>h.2.1 (mem_erase.mp hh).2),
      card_erase_of_mem h.1]
    have hp : 0<A.card:=card_pos.mpr ⟨i,h.1⟩
    omega
  · simp [rankMap,h]

theorem rankShift_profile (i z : α) (F : Finset (Finset α)) (k:ℕ) :
    ((rankShift i z F).filter (fun A=>A.card=k)).card=
      (F.filter (fun A=>A.card=k)).card := by
  classical
  have he : (rankShift i z F).filter (fun A=>A.card=k)=
      (F.filter (fun A=>A.card=k)).image (rankMap i z F) := by
    ext A
    simp only [rankShift,mem_filter,mem_image]
    constructor
    · rintro ⟨⟨B,hB,rfl⟩,hc⟩
      exact ⟨B,⟨hB,by simpa only [rankMap_card] using hc⟩,rfl⟩
    · rintro ⟨B,⟨hB,hc⟩,rfl⟩
      exact ⟨⟨B,hB,rfl⟩,by simpa only [rankMap_card] using hc⟩
  rw [he,card_image_of_injOn]
  exact (rankMap_inj i z F).mono (by intro A hA; exact (mem_filter.mp hA).1)

theorem rankShift_supported {S : Finset α} {F : Finset (Finset α)}
    (hF:Supported S F) (i:α) {z:α} (hz:z∈S) :
    Supported S (rankShift i z F) := by
  classical
  intro A hA
  obtain ⟨B,hB,rfl⟩:=mem_image.mp hA
  by_cases h:rankMoves i z F B
  · rw [rankMap,ite_eq_left h,rankTarget]
    exact insert_subset hz ((erase_subset _ _).trans (hF B hB))
  · simpa [rankMap,h] using hF B hB

theorem rankTarget_both_card {i z : α} {A B : Finset α}
    (hi:i∈A) (hj:i∈B) (hz:z∉A) (_hw:z∉B) :
    (rankTarget i z A∩ rankTarget i z B).card=(A∩B).card := by
  have he : rankTarget i z A∩ rankTarget i z B=insert z ((A∩B).erase i) := by
    ext x
    simp only [rankTarget,mem_inter,mem_insert,mem_erase]
    tauto
  rw [he,card_insert_of_notMem (by simp [hz]),card_erase_of_mem (mem_inter.mpr ⟨hi,hj⟩)]
  have hp:0<(A∩B).card:=card_pos.mpr ⟨i,mem_inter.mpr ⟨hi,hj⟩⟩
  omega

theorem rankTarget_one_ge {t:ℕ} {i z:α} {F:Finset (Finset α)}
    (hF:TIntersect t F) {A B:Finset α} (hA:A∈F) (hB:B∈F)
    (ha:rankMoves i z F A) (hb:¬rankMoves i z F B) :
    t≤(rankTarget i z A∩B).card := by
  by_cases hi:i∈B
  · by_cases hz:z∈B
    · have he : rankTarget i z A∩B=insert z ((A∩B).erase i) := by
        simp only [rankTarget,insert_inter_of_mem hz,erase_inter]
      rw [he,card_insert_of_notMem (by simp [ha.2.1]),
        card_erase_of_mem (mem_inter.mpr ⟨ha.1,hi⟩)]
      have hp:0<(A∩B).card:=card_pos.mpr ⟨i,mem_inter.mpr ⟨ha.1,hi⟩⟩
      have ht:=hF A hA B hB
      omega
    · have hB':rankTarget i z B∈F := by
        by_contra h
        exact hb ⟨hi,hz,h⟩
      have he : rankTarget i z A∩B=A∩ rankTarget i z B := by
        rw [rankTarget,rankTarget,insert_inter_of_notMem hz,
          inter_insert_of_notMem ha.2.1,erase_inter,inter_erase]
      rw [he]
      exact hF A hA _ hB'
  · apply (hF A hA B hB).trans (card_le_card ?_)
    intro x hx
    obtain ⟨hxa,hxb⟩:=mem_inter.mp hx
    exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨fun e=>hi (e ▸ hxb),hxa⟩),hxb⟩

theorem rankShift_intersect {t:ℕ} {F:Finset (Finset α)} (hF:TIntersect t F)
    (i z:α) : TIntersect t (rankShift i z F) := by
  classical
  intro A hA B hB
  obtain ⟨A',hA',rfl⟩:=mem_image.mp hA
  obtain ⟨B',hB',rfl⟩:=mem_image.mp hB
  by_cases ha:rankMoves i z F A' <;> by_cases hb:rankMoves i z F B'
  · simpa [rankMap,ha,hb,rankTarget_both_card ha.1 hb.1 ha.2.1 hb.2.1] using hF A' hA' B' hB'
  · simpa [rankMap,ha,hb] using rankTarget_one_ge hF hA' hB' ha hb
  · rw [rankMap,ite_eq_right ha,rankMap,ite_eq_left hb,inter_comm]
    exact rankTarget_one_ge hF hB' hA' hb ha
  · simpa [rankMap,ha,hb] using hF A' hA' B' hB'

def RankStable (z : α) (F : Finset (Finset α)) : Prop :=
  ∀ A∈F,z∉A→∀i∈A,rankTarget i z A∈F

theorem rankShift_absent_lt {F:Finset (Finset α)} {i z:α} {A:Finset α}
    (hA:A∈F)(ha:rankMoves i z F A) :
    ((rankShift i z F).nonMemberSubfamily z).card < (F.nonMemberSubfamily z).card := by
  classical
  have hsub : (rankShift i z F).nonMemberSubfamily z⊆F.nonMemberSubfamily z := by
    intro B hB
    obtain ⟨hB,hz⟩:=mem_nonMemberSubfamily.mp hB
    obtain ⟨C,hC,rfl⟩:=mem_image.mp hB
    by_cases hc:rankMoves i z F C
    · simp [rankMap,hc,rankTarget] at hz
    · simpa [rankMap,hc] using mem_nonMemberSubfamily.mpr ⟨hC,by simpa [rankMap,hc] using hz⟩
  have hnot : A∉(rankShift i z F).nonMemberSubfamily z := by
    intro h
    obtain ⟨h,hz⟩:=mem_nonMemberSubfamily.mp h
    obtain ⟨B,hB,he⟩:=mem_image.mp h
    by_cases hb:rankMoves i z F B
    · have hzB:z∈rankMap i z F B:=by simp [rankMap,hb,rankTarget]
      exact ha.2.1 (he ▸ hzB)
    · rw [rankMap,ite_eq_right hb] at he
      exact hb (he.symm ▸ ha)
  exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun e =>hnot (e.symm ▸
    mem_nonMemberSubfamily.mpr ⟨hA,ha.2.1⟩)⟩)

theorem exists_rank_stable {S:Finset α} {z:α} (hz:z∈S)
    {t:ℕ} (F:Finset (Finset α)) (hS:Supported S F) (hF:TIntersect t F) :
    ∃ G:Finset (Finset α), Supported S G ∧ TIntersect t G ∧ G.card=F.card ∧
      (∀k:ℕ,(G.filter (fun A=>A.card=k)).card=(F.filter (fun A=>A.card=k)).card) ∧
      RankStable z G := by
  classical
  let P := fun n : ℕ => ∀ F:Finset (Finset α), (F.nonMemberSubfamily z).card≤n →
    Supported S F → TIntersect t F →
    ∃ G:Finset (Finset α), Supported S G ∧ TIntersect t G ∧ G.card=F.card ∧
      (∀k:ℕ,(G.filter (fun A=>A.card=k)).card=(F.filter (fun A=>A.card=k)).card) ∧
      RankStable z G
  have hp:∀n:ℕ,P n := by
    intro n
    induction n with
    | zero =>
      intro F hN hS hF
      refine ⟨F,hS,hF,rfl,fun _=>rfl,?_⟩
      intro A hA hzA
      have hh := mem_nonMemberSubfamily.mpr ⟨hA,hzA⟩
      have he : 0<(F.nonMemberSubfamily z).card:=card_pos.mpr ⟨A,hh⟩
      omega
    | succ n ih =>
      intro F hN hS hF
      by_cases h:RankStable z F
      · exact ⟨F,hS,hF,rfl,fun _=>rfl,h⟩
      · unfold RankStable at h
        push Not at h
        obtain ⟨A,hA,hzA,i,hi,hnot⟩:=h
        have hh : rankMoves i z F A:=⟨hi,hzA,hnot⟩
        have hlt:=rankShift_absent_lt hA hh
        obtain ⟨G,hGS,hGI,hGc,hGP,hGst⟩:=ih (rankShift i z F) (by omega)
          (rankShift_supported hS i hz) (rankShift_intersect hF i z)
        exact ⟨G,hGS,hGI,hGc.trans (rankShift_card i z F),
          fun k=>(hGP k).trans (rankShift_profile i z F k),hGst⟩
  exact hp _ F le_rfl hS hF

end FSS1986.DiameterProof
