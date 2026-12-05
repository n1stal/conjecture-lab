/- Independent exact nonstar ledger based on the mathematical
   second-maximum proof of 2026-12-04. -/
module
public import CoreRepair

@[expose] public section
namespace Erdos272Eventual
open Finset Erdos272Prior
open scoped Classical

noncomputable def secondAvoiders (c : ℕ) (F : Finset (Finset ℕ)) :=
  F.filter (fun S=>c∉S)
noncomputable def secondCentered (c : ℕ) (F : Finset (Finset ℕ)) :=
  F.filter (fun S=>c∈S)
noncomputable def secondAP (G : Finset (Finset ℕ)) :=
  G.filter (fun S=>4≤S.card ∧ ¬IsCrooked S)
noncomputable def secondBad (c : ℕ) (G Q : Finset (Finset ℕ)) :=
  G.filter (fun S=>4≤S.card ∧ IsCrooked S ∧
     ∀ W,IsWitnessPair S c W→W∈Q)

lemma second_partition (c : ℕ) (F : Finset (Finset ℕ)) :
    (secondCentered c F).card+(secondAvoiders c F).card=F.card := by
  unfold secondCentered secondAvoiders
  exact Finset.card_filter_add_card_filter_not (s:=F) (fun S=>c∈S)

lemma second_small_cap {n c : ℕ} {F : Finset (Finset ℕ)}
    (hF : Erdos272.IsArithInterSet n F)
    (hA : (secondAvoiders c F).Nonempty) :
    ((secondCentered c F).filter (fun S=>S.card≤2)).card≤
      (commonCore n (secondAvoiders c F)).card := by
  classical
  let U := commonCore n (secondAvoiders c F)
  let Sm := (secondCentered c F).filter (fun S=>S.card≤2)
  have hcover : Sm⊆U.image (fun x=>({c,x}:Finset ℕ)) := by
    intro S hS
    obtain ⟨hSG,hcard⟩ := Finset.mem_filter.mp hS
    obtain ⟨hSF,hcS⟩ := Finset.mem_filter.mp hSG
    have hSsub := Finset.mem_powerset.mp (hF.1 hSF)
    have htwo : S.card=2 := by
      by_contra hne
      have hpos : 0<S.card := Finset.card_pos.mpr ⟨c,hcS⟩
      have hone : S.card=1 := by omega
      obtain ⟨x,he⟩ := Finset.card_eq_one.mp hone
      have hcX : c=x := by rw [he] at hcS;simpa using hcS
      have hSc : S={c} := by rw [he,hcX]
      obtain ⟨B,hB⟩ := hA
      obtain ⟨hBF,hcB⟩ := Finset.mem_filter.mp hB
      have hneS : S≠B := by intro h;exact hcB (h ▸ hcS)
      obtain ⟨y,hy⟩ := arithInter_nonempty hF hSF hBF hneS
      obtain ⟨hyS,hyB⟩ := Finset.mem_inter.mp hy
      rw [hSc] at hyS
      have hyc : y=c := by simpa using hyS
      exact hcB (hyc ▸ hyB)
    have hecard : (S.erase c).card=1 := by rw [Finset.card_erase_of_mem hcS,htwo]
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hecard
    have hS' : S={c,x} := by rw [←Finset.insert_erase hcS,hx]
    have hxS : x∈S := by rw [hS'];simp
    have hxU : x∈U := by
      apply commonCore_mem.mpr
      refine ⟨hSsub hxS,?_⟩
      intro B hB
      obtain ⟨hBF,hcB⟩ := Finset.mem_filter.mp hB
      have hneS : S≠B := by intro h;exact hcB (h ▸ hcS)
      obtain ⟨y,hy⟩ := arithInter_nonempty hF hSF hBF hneS
      obtain ⟨hyS,hyB⟩ := Finset.mem_inter.mp hy
      rw [hS'] at hyS
      rcases Finset.mem_insert.mp hyS with hyc|hyx
      · exact (hcB (hyc ▸ hyB)).elim
      · have h := Finset.mem_singleton.mp hyx
        exact h ▸ hyB
    exact Finset.mem_image.mpr ⟨x,hxU,hS'.symm⟩
  exact (Finset.card_le_card hcover).trans Finset.card_image_le

namespace APModels
variable {n c : ℕ} {A : Finset (Finset ℕ)} (M : APModels n c A)

noncomputable def positiveLines : Finset ℕ :=
  (Icc 1 n).filter (fun d=>(M.linePairs d).card<(M.lineMembers d).card)

lemma positive_line_extents {d : ℕ} (hd : d∈M.positiveLines) :
    0<d ∧ 2≤M.leftMax d ∧ 2≤M.rightMax d := by
  obtain ⟨hdi,hpos⟩ := Finset.mem_filter.mp hd
  have h1 := M.line_defect d
  refine ⟨(Finset.mem_Icc.mp hdi).1,?_⟩
  by_contra hno
  rw [if_neg hno] at h1
  omega

noncomputable def defectTickets : Finset (Finset ℕ) :=
  M.positiveLines.image (fun d=>({c-2*d,c-d}:Finset ℕ))

lemma ticket_distance_bound (hsub : ∀ S∈A,S⊆Icc 1 n)
    {d : ℕ} (hd : d∈M.positiveLines) : 2*d≤c-1 := by
  have hh := M.positive_line_extents hd
  exact (Nat.le_div_iff_mul_le hh.1).mp (hh.2.1.trans
     (M.maxima_sharp hsub hh.1).1)

lemma defectTickets_card (hsub : ∀ S∈A,S⊆Icc 1 n) :
    M.defectTickets.card=M.positiveLines.card := by
  unfold defectTickets
  apply Finset.card_image_of_injOn
  intro d hd e he heq
  have hd0 := (M.positive_line_extents hd).1
  have he0 := (M.positive_line_extents he).1
  have hdB := M.ticket_distance_bound hsub hd
  have heB := M.ticket_distance_bound hsub he
  have hsort := sorted_pair_finset_injective
    (show c-2*d<c-d by omega) (show c-2*e<c-e by omega) heq
  have h2 := congrArg Prod.snd hsort
  change c-d=c-e at h2
  omega

lemma defectTicket_good {Q : Finset ℕ} (hsub : ∀ S∈A,S⊆Icc 1 n)
    (hQ : Q∈M.defectTickets) : ¬IsCrooked (insert c Q) := by
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hQ
  have hB := M.ticket_distance_bound hsub hd
  have hd0 := (M.positive_line_extents hd).1
  have hmodel : insert c ({c-2*d,c-d}:Finset ℕ)=natAP (c-2*d) d 3 := by
    ext x
    rw [mem_natAP]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (rfl|rfl|rfl)
      · exact ⟨2,by decide,by omega⟩
      · exact ⟨0,by decide,by omega⟩
      · exact ⟨1,by decide,by omega⟩
    · rintro ⟨i,hi,he⟩
      have hcases : i=0 ∨ i=1 ∨ i=2 := by omega
      rcases hcases with rfl|rfl|rfl <;> (try simp at he) <;> omega
  intro hC
  apply hC
  rw [hmodel]
  exact ⟨3,natAP_isAP hd0⟩

lemma defectTicket_sub_link (hcI : c∈Icc 1 n)
    (hsub : ∀ S∈A,S⊆Icc 1 n) : M.defectTickets⊆linkPairs n c := by
  intro Q hQ
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hQ
  have hB := M.ticket_distance_bound hsub hd
  have hd0 := (M.positive_line_extents hd).1
  have hcN := (Finset.mem_Icc.mp hcI).2
  apply Finset.mem_powersetCard.mpr
  refine ⟨?_,by simp [show c-2*d≠c-d by omega]⟩
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl <;>
    exact Finset.mem_erase.mpr ⟨by omega,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩

lemma positive_total_defect_le : A.card≤M.totalPairs.card+M.positiveLines.card := by
  have hline : ∀ d∈Icc 1 n,(M.lineMembers d).card≤(M.linePairs d).card+
      (if d∈M.positiveLines then 1 else 0) := by
    intro d hd
    by_cases hp : d∈M.positiveLines
    · rw [if_pos hp]
      have h := M.line_defect d
      split at h <;> omega
    · rw [if_neg hp]
      have he : ¬(M.linePairs d).card<(M.lineMembers d).card := by
        intro hlt;exact hp (Finset.mem_filter.mpr ⟨hd,hlt⟩)
      omega
  have hsum := Finset.sum_le_sum hline
  rw [Finset.sum_add_distrib,M.lineMembers_sum_card,←M.totalPairs_card] at hsum
  have he : (∑ d∈Icc 1 n,if d∈M.positiveLines then 1 else 0)=M.positiveLines.card := by
    rw [Finset.sum_boole]
    have hh : (Icc 1 n).filter (fun d=>d∈M.positiveLines)=M.positiveLines := by
      ext d
      simp only [Finset.mem_filter]
      exact and_iff_right_of_imp (fun hd=>(Finset.mem_filter.mp hd).1)
    rw [hh]
    rfl
  omega

end APModels

/-- Exact missing-small and missing-triple ledger. -/
theorem second_centered_ledger {n c cap : ℕ} {F Q : Finset (Finset ℕ)}
    (hcI : c∈Icc 1 n) (hF : Erdos272.IsArithInterSet n F)
    (hcap : ((secondCentered c F).filter (fun S=>S.card≤2)).card≤cap)
    (hQsub : Q⊆linkPairs n c) (hQforbid : ∀ P∈Q,insert c P∉F) :
    ∃ M : APModels n c (secondAP (secondCentered c F)),
    (secondCentered c F).card+(M.totalPairs∪Q).card≤
      cap+(n-1).choose 2+(secondAP (secondCentered c F)).card+
        (secondBad c (secondCentered c F) Q).card := by
  classical
  let G := secondCentered c F
  let A := secondAP G
  let B := secondBad c G Q
  let GOOD := G.filter (fun S=>4≤S.card ∧ IsCrooked S ∧
    ∃ W,IsWitnessPair S c W ∧ W∉Q)
  have hGF : G⊆F := Finset.filter_subset _ _
  have hAG : A⊆G := Finset.filter_subset _ _
  have hsub : ∀ S∈A,S⊆Icc 1 n := fun S hS=>Finset.mem_powerset.mp (hF.1 (hGF (hAG hS)))
  have hlarge : ∀ S∈A,4≤S.card := fun S hS=>(Finset.mem_filter.mp hS).2.1
  have hap : ∀ S∈A,¬IsCrooked S := fun S hS=>(Finset.mem_filter.mp hS).2.2
  have hcG : ∀ S∈G,c∈S := fun S hS=>(Finset.mem_filter.mp hS).2
  let M := makeAPModels hsub (fun S hS=>of_not_not (hap S hS)) hlarge
    (fun S hS=>hcG S (hAG hS))
  refine ⟨M,?_⟩
  let P := M.totalPairs∪Q
  have hPsub : P⊆linkPairs n c := Finset.union_subset (M.totalPairs_sub hsub) hQsub
  have hforbid : ∀ W∈P,insert c W∉G := by
    intro W hW hWG
    rcases Finset.mem_union.mp hW with hW|hW
    · exact M.totalPairs_forbid hF (hAG.trans hGF) (fun S hS=>hcG S (hAG hS))
        hlarge W hW (hGF hWG)
    · exact hQforbid W hW (hGF hWG)
  have hGoodSub : GOOD⊆G.filter (fun S=>4≤S.card) := by
    intro S hS
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).1,
      (Finset.mem_filter.mp hS).2.1⟩
  have hw : ∀ S∈GOOD,∃ W,IsWitnessPair S c W ∧ W∉P := by
    intro S hS
    obtain ⟨hSG,hLg,hC,W,hW,hWQ⟩ := Finset.mem_filter.mp hS
    refine ⟨W,hW,?_⟩
    intro hWP
    rcases Finset.mem_union.mp hWP with hh|hh
    · exact M.witness_outside_AP_pool hF (hAG.trans hGF)
        (fun T hT=>hcG T (hAG hT)) hap (hGF hSG) (hcG S hSG) hC hW hh
    · exact hWQ hh
  have hcount := centered_forbidden_budget_cap (admissible_subfamily hF hGF)
    hcI hcG hcap hGoodSub hPsub hforbid hw
  have hrest : G.filter (fun S=>4≤S.card)\GOOD=A∪B := by
    ext S
    simp only [G,A,B,GOOD,secondAP,secondBad,Finset.mem_sdiff,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hS,hL⟩,hNo⟩
      by_cases hC:IsCrooked S
      · right
        refine ⟨hS,hL,hC,?_⟩
        intro W hW
        by_contra hWQ
        exact hNo ⟨hS,hL,hC,⟨W,hW,hWQ⟩⟩
      · exact Or.inl ⟨hS,hL,hC⟩
    · rintro (⟨hS,hL,hNC⟩|⟨hS,hL,hC,hAll⟩)
      · refine ⟨⟨hS,hL⟩,?_⟩
        rintro ⟨_,_,hC,_⟩
        exact hNC hC
      · refine ⟨⟨hS,hL⟩,?_⟩
        rintro ⟨_,_,_,W,hW,hWQ⟩
        exact hWQ (hAll W hW)
  rw [hrest] at hcount
  have hu := Finset.card_union_le A B
  have hh := Nat.add_le_add_left hu (cap+(n-1).choose 2)
  exact hcount.trans (by simpa only [Nat.add_assoc] using hh)

/-- Distinct intrinsic private pairs and good tickets are mutually exclusive.
The precise budget applies to any residual pool V, independently of its source. -/
theorem second_ticket_ledger {n c : ℕ} {F D V E : Finset (Finset ℕ)}
    (hF : Erdos272.IsArithInterSet n F) (hDF : D⊆F)
    (hc : ∀ S∈D,c∈S) (hEsub : E⊆V)
    (hEgood : ∀ W∈E,¬IsCrooked (insert c W))
    (hw : ∀ S∈D,∃ W,IsWitnessPair S c W ∧ W∈V) :
    D.card+E.card≤V.card := by
  classical
  have hex : ∀ S : {S // S∈D},∃ W,IsWitnessPair S.val c W ∧ W∈V :=
    fun S=>hw S.val S.property
  choose w hW hWV using hex
  let W := (Finset.univ : Finset {S // S∈D}).image w
  have hwinj : Function.Injective w := by
    intro S T he
    have hWT : w S⊆T.val := by rw [he];exact (hW T).2.1.trans (Finset.erase_subset _ _)
    have hident := witness_pair_private hF (hDF S.property) (hDF T.property)
      (hc S.val S.property) (hc T.val T.property) (hW S) hWT
    exact Subtype.ext hident.symm
  have hWcard : W.card=D.card := by
    unfold W
    rw [Finset.card_image_of_injective _ hwinj]
    simp
  have hWsub : W⊆V := by
    intro Q hQ
    obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hQ
    exact hWV S
  have hdis : Disjoint W E := by
    rw [Finset.disjoint_left]
    intro Q hQ hQE
    obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hQ
    have hnon := hEgood (w S) hQE
    have hAP : ∃ l : ℕ∞,((insert c (w S):Finset ℕ):Set ℕ).IsAPOfLength l := of_not_not hnon
    apply (hW S).2.2
    exact ⟨insert c (w S),Finset.insert_subset (hc S.val S.property)
      ((hW S).2.1.trans (Finset.erase_subset _ _)),hAP,Subset.rfl⟩
  have hcard := Finset.card_le_card (Finset.union_subset hWsub hEsub)
  rw [Finset.card_union_of_disjoint hdis,hWcard] at hcard
  exact hcard

end Erdos272Eventual
