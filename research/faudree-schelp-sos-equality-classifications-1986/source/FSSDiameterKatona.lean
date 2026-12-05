module
public import FSSDiameterRankShift

@[expose] public section
namespace FSS1986.DiameterProof
open Finset
open scoped BigOperators Classical
variable {α : Type*} [DecidableEq α]

theorem intersecting_half {S : Finset α} {F : Finset (Finset α)}
    (hS:Supported S F) (hF:TIntersect 1 F) :
    2*F.card≤S.powerset.card := by
  classical
  let G:=F.image (fun A=>S\A)
  have hGc:G.card=F.card:=complement_card hS
  have hdis : Disjoint F G := by
    apply disjoint_left.mpr
    intro A hA hG
    obtain ⟨B,hB,rfl⟩:=mem_image.mp hG
    have hie : (S\B)∩B=∅ := by ext x; simp
    have h:=hF _ hA _ hB
    rw [hie,card_empty] at h
    omega
  have hsub : F∪G⊆S.powerset := by
    intro A hA
    rcases mem_union.mp hA with hA|hA
    · exact mem_powerset.mpr (hS A hA)
    · obtain ⟨B,hB,rfl⟩:=mem_image.mp hA
      exact mem_powerset.mpr sdiff_subset
  have h:=card_le_card hsub
  rw [card_union_of_disjoint hdis,hGc] at h
  omega

theorem top_half {S : Finset α} {r:ℕ} (h:S.card=2*r+1) :
    2*(TopBall S r).card=S.powerset.card := by
  classical
  have hdis : Disjoint (TopBall S r) (LowBall S r) := by
    apply disjoint_left.mpr
    intro A hA hB
    have hA':= (mem_topBall.mp hA).2
    have hB':= (mem_lowBall.mp hB).2
    omega
  have he : TopBall S r∪LowBall S r=S.powerset := by
    ext A
    simp only [mem_union,mem_topBall,mem_lowBall,mem_powerset]
    constructor
    · exact fun h=>h.elim And.left And.left
    · intro hs
      by_cases ha:A.card≤r
      · exact Or.inr ⟨hs,ha⟩
      · exact Or.inl ⟨hs,by omega⟩
  rw [←he,card_union_of_disjoint hdis,←top_low_card]
  omega

theorem rankStable_absent {t:ℕ} {F:Finset (Finset α)} {z:α}
    (ht:0<t) (hF:TIntersect t F) (hSt:RankStable z F) :
    TIntersect (t+1) (F.nonMemberSubfamily z) := by
  classical
  intro A hA B hB
  obtain ⟨hA,hzA⟩:=mem_nonMemberSubfamily.mp hA
  obtain ⟨hB,hzB⟩:=mem_nonMemberSubfamily.mp hB
  have h:=hF A hA B hB
  by_contra! hn
  have hh : (A∩B).card=t := by omega
  obtain ⟨i,hi⟩:=card_pos.mp (show 0<(A∩B).card by omega)
  have ha:=hSt A hA hzA i (mem_inter.mp hi).1
  have hc:=hF _ ha B hB
  rw [rankTarget,insert_inter_of_notMem hzB,erase_inter,card_erase_of_mem hi,hh] at hc
  omega

theorem rank_present {t:ℕ} {F:Finset (Finset α)} (hF:TIntersect t F) (z:α) :
    TIntersect (t-1) (F.memberSubfamily z) := by
  intro A hA B hB
  obtain ⟨hA,hzA⟩:=mem_memberSubfamily.mp hA
  obtain ⟨hB,hzB⟩:=mem_memberSubfamily.mp hB
  have he:insert z A∩insert z B=insert z (A∩B) := by
    ext x
    simp only [mem_inter,mem_insert]
    tauto
  have h:=hF _ hA _ hB
  rw [he,card_insert_of_notMem (by simp [hzA])] at h
  omega

theorem rank_present_bound_of_top_absent {S:Finset α} {r t:ℕ} {z:α}
    {F:Finset (Finset α)} (hS:Supported S F) (hz:z∈S)
    (ht:0<t) (htS:S.card=t+2*(r+1)) (hF:TIntersect t F)
    (hA:F.nonMemberSubfamily z=TopBall (S.erase z) r) :
    F.memberSubfamily z⊆TopBall (S.erase z) (r+1) := by
  classical
  intro A hA'
  have hAS: A⊆S.erase z:=(slice_supported hS z).2 A hA'
  obtain ⟨hAF,hzA⟩:=mem_memberSubfamily.mp hA'
  let q:=min A.card r
  obtain ⟨D,hDA,hDcard⟩:=exists_subset_card_eq (s:=A) (n:=q) (min_le_left _ _)
  let B:Finset α:=(S.erase z)\D
  have hDS:=hDA.trans hAS
  have hDle:=card_le_card hDS
  have hB: B∈TopBall (S.erase z) r := by
    refine mem_topBall.mpr ⟨sdiff_subset,?_⟩
    change (S.erase z).card≤((S.erase z)\D).card+r
    rw [card_sdiff_of_subset hDS,hDcard]
    have hqr : q≤r:=min_le_right _ _
    omega
  have hB' : B∈F := (mem_nonMemberSubfamily.mp (hA.symm ▸ hB)).1
  have hzB : z∉B := by simp [B]
  have he : insert z A∩B=A\D := by
    rw [insert_inter_of_notMem hzB]
    ext x
    simp only [B,mem_inter,mem_sdiff]
    exact ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,hAS h.1,h.2⟩⟩
  have h:=hF _ hAF _ hB'
  rw [he,card_sdiff_of_subset hDA,hDcard] at h
  have hq : q=r := by
    by_contra hh
    have hlt : A.card<r := by
      by_contra hn
      have hr : r≤A.card:=by omega
      exact hh (min_eq_right hr)
    have hqq:q=A.card:=min_eq_left hlt.le
    omega
  rw [hq] at h
  exact mem_topBall.mpr ⟨hAS,by rw [card_erase_of_mem hz]; omega⟩

theorem same_profile_top {S:Finset α} {r:ℕ} {F:Finset (Finset α)}
    (hS:Supported S F) (hC:F.card=(TopBall S r).card)
    (hp:∀k:ℕ,(F.filter (fun A=>A.card=k)).card=
      ((TopBall S r).filter (fun A=>A.card=k)).card) : F=TopBall S r := by
  classical
  apply eq_of_subset_of_card_le _ hC.ge
  intro A hA
  refine mem_topBall.mpr ⟨hS A hA,?_⟩
  by_contra! hbad
  have hm:A∈F.filter (fun B=>B.card=A.card):=mem_filter.mpr ⟨hA,rfl⟩
  have hc:0<(F.filter (fun B=>B.card=A.card)).card:=card_pos.mpr ⟨A,hm⟩
  rw [hp] at hc
  obtain ⟨B,hB⟩:=card_pos.mp hc
  obtain ⟨hB,hBA⟩:=mem_filter.mp hB
  have ht:=(mem_topBall.mp hB).2
  omega

/-- Katona's even-parity intersection bound with uniqueness for t≥2.
The proof is a z-compression induction, rather than using a shadow theorem.
Credit: Katona (1964), even union theorem. -/
theorem katona_even_aux (n:ℕ) :
    ∀ (S:Finset α) (r:ℕ) (F:Finset (Finset α)),S.card=n→
      2*r<n → Supported S F → TIntersect (n-2*r) F →
      F.card≤(TopBall S r).card ∧
      (2*r+2≤n → F.card=(TopBall S r).card → F=TopBall S r) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S r F hSn hr hS hF
    cases r with
    | zero =>
      have hsub : F⊆TopBall S 0 := by
        intro A hA
        have ha:=hF A hA A hA
        rw [inter_self] at ha
        exact mem_topBall.mpr ⟨hS A hA,by omega⟩
      exact ⟨card_le_card hsub,fun _ hc=>eq_of_subset_of_card_le hsub hc.ge⟩
    | succ r =>
      by_cases h1:n=2*(r+1)+1
      · have ht:n-2*(r+1)=1:=by omega
        rw [ht] at hF
        have h:=intersecting_half hS hF
        have hb:=top_half (S:=S) (r:=r+1) (by omega)
        exact ⟨by omega,fun h _=>by omega⟩
      have ht:2≤n-2*(r+1):=by omega
      obtain ⟨z,hz⟩:=card_pos.mp (show 0<S.card by omega)
      obtain ⟨G,hGS,hGI,hGc,hGP,hGst⟩:=exists_rank_stable hz F hS hF
      have hcard:=card_erase_of_mem hz
      have hsm:(S.erase z).card<n:=by omega
      have hSupp:=slice_supported hGS z
      have ha:=rankStable_absent (show 0<n-2*(r+1) by omega) hGI hGst
      have hp:=rank_present hGI z
      have ha' : TIntersect ((S.erase z).card-2*r) (G.nonMemberSubfamily z) := by
        rw [show (S.erase z).card-2*r=n-2*(r+1)+1 by omega]
        exact ha
      have hp' : TIntersect ((S.erase z).card-2*(r+1)) (G.memberSubfamily z) := by
        rw [show (S.erase z).card-2*(r+1)=(n-2*(r+1))-1 by omega]
        exact hp
      obtain ⟨h0,h0eq⟩:=ih _ hsm _ r _ rfl (by omega) hSupp.1 ha'
      obtain ⟨h1,h1eq⟩:=ih _ hsm _ (r+1) _ rfl (by omega) hSupp.2 hp'
      have hparts:=card_memberSubfamily_add_card_nonMemberSubfamily z G
      have hpartsB:=card_memberSubfamily_add_card_nonMemberSubfamily z (TopBall S (r+1))
      obtain ⟨hb0,hb1⟩:=topBall_slices hz r
      rw [hb0,hb1] at hpartsB
      refine ⟨by omega,?_⟩
      intro hn hEq
      have h0Eq : (G.nonMemberSubfamily z).card=(TopBall (S.erase z) r).card:=by omega
      have h1Eq : (G.memberSubfamily z).card=(TopBall (S.erase z) (r+1)).card:=by omega
      have h0set:=h0eq (by omega) h0Eq
      have h1sub:=rank_present_bound_of_top_absent hGS hz (show 0<n-2*(r+1) by omega)
        (show S.card=(n-2*(r+1))+2*(r+1) by omega) hGI h0set
      have h1set:=eq_of_subset_of_card_le h1sub h1Eq.ge
      have hG : G=TopBall S (r+1) := by
        ext A
        by_cases hzA:z∈A
        · have he:insert z (A.erase z)=A:=insert_erase hzA
          have hh:=congrArg (fun Q:Finset (Finset α)=>A.erase z∈Q) (h1set.trans hb1.symm)
          simpa [mem_memberSubfamily,he] using Iff.of_eq hh
        · have hh:=congrArg (fun Q:Finset (Finset α)=>A∈Q) (h0set.trans hb0.symm)
          simpa [mem_nonMemberSubfamily,hzA] using Iff.of_eq hh
      exact same_profile_top hS hEq (fun k=>by simpa [hG] using (hGP k).symm)

theorem katona_even {S:Finset α} {r:ℕ} {F:Finset (Finset α)}
    (hr:2*r<S.card) (hS:Supported S F) (hF:TIntersect (S.card-2*r) F) :
    F.card≤(TopBall S r).card ∧
      (2*r+2≤S.card → F.card=(TopBall S r).card → F=TopBall S r) :=
  katona_even_aux S.card S r F rfl hr hS hF

end FSS1986.DiameterProof
