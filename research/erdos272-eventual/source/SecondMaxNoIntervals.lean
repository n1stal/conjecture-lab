/- Exact nonstar ledger with no interval avoider. -/
module
public import SecondMaxFewAvoiders
public import SecondMaxIntervalGeometry

@[expose] public section
namespace Erdos272Eventual
open Finset Erdos272Prior
open scoped Classical

lemma omitted_core_card_sum {n c : ℕ} {A : Finset (Finset ℕ)}
    (hcI : c∈Icc 1 n) (hne : A.Nonempty) (hno : ∀ B∈A,c∉B) :
    (commonCore n A).card+(omittedPoints n c A).card=n-1 := by
  classical
  let U := commonCore n A
  let V := (Icc 1 n).erase c
  have hU : U⊆V := by
    intro x hx
    obtain ⟨hxI,hxA⟩ := commonCore_mem.mp hx
    obtain ⟨B,hB⟩ := hne
    refine Finset.mem_erase.mpr ⟨?_,hxI⟩
    intro he
    exact hno B hB (he ▸ hxA B hB)
  have hO : omittedPoints n c A=V\U := by
    ext x
    simp only [omittedPoints,V,U,Finset.mem_filter,Finset.mem_sdiff,commonCore_mem]
    constructor
    · rintro ⟨hxe,B,hB,hxB⟩
      exact ⟨hxe,fun h=>hxB (h.2 B hB)⟩
    · rintro ⟨hxe,hnot⟩
      refine ⟨hxe,?_⟩
      by_contra hnone
      apply hnot
      refine ⟨Finset.mem_of_mem_erase hxe,?_⟩
      intro B hB
      by_contra hno'
      exact hnone ⟨B,hB,hno'⟩
  rw [hO]
  change U.card+(V\U).card=n-1
  have hh := Finset.card_sdiff_add_card_eq_card hU
  have hV : V.card=n-1 := by
    dsimp [V]
    rw [Finset.card_erase_of_mem hcI,Nat.card_Icc]
    omega
  rw [hV] at hh
  omega

lemma noninterval_avoiders_le_omission {n c p : ℕ} {A : Finset (Finset ℕ)}
    (hA2 : 2≤A.card) (hsub : ∀ S∈A,S⊆Icc 1 n) (hno : ∀ S∈A,c∉S)
    (hp : ∀ S∈A,p∈S) (hpair : ∀ S∈A,∀ T∈A,S≠T→IsInterval (S∩T))
    (hNI : ∀ S∈A,¬IsInterval S) :
    A.card≤(omittedPoints n c A).card := by
  classical
  have hex : ∀ S : {S // S∈A},∃ x∈S.val,∀ T∈A,T≠S.val→x∉T :=
    fun S=>noninterval_has_private_point S.property hp hpair (hNI S.val S.property)
  choose f hf hpriv using hex
  have hmaps : Set.MapsTo f (↑(Finset.univ : Finset {S // S∈A}):Set _)
      (↑(omittedPoints n c A):Set ℕ) := by
    intro S _
    obtain ⟨T,hT,hne⟩ := another_member_of_two hA2 S.property
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨by intro he;exact hno S.val S.property (he ▸ hf S),hsub S.val S.property (hf S)⟩,
      T,hT,hpriv S T hT hne⟩
  have hinj : Function.Injective f := by
    intro S T he
    apply Subtype.ext
    by_contra hne
    exact hpriv S T.val T.property (fun h=>hne h.symm) (he.symm ▸ hf T)
  simpa using Finset.card_le_card_of_injOn f hmaps hinj.injOn

lemma negative_private {c p x : ℕ} {A : Finset (Finset ℕ)}
    (hxp : x<c) (hcp : c<p) (hno : ∀ S∈A,c∉S)
    (hp : ∀ S∈A,p∈S) (hpair : ∀ S∈A,∀ T∈A,S≠T→IsInterval (S∩T)) :
    (A.filter (fun S=>x∈S)).card≤1 := by
  classical
  apply Finset.card_le_one.mpr
  intro S hS T hT
  obtain ⟨hSA,hxS⟩ := Finset.mem_filter.mp hS
  obtain ⟨hTA,hxT⟩ := Finset.mem_filter.mp hT
  by_contra hne
  obtain ⟨a,b,hrep⟩ := hpair S hSA T hTA hne
  have hxST : x∈S∩T := Finset.mem_inter.mpr ⟨hxS,hxT⟩
  have hpST : p∈S∩T := Finset.mem_inter.mpr ⟨hp S hSA,hp T hTA⟩
  rw [hrep] at hxST hpST
  have hcST : c∈S∩T := by
    rw [hrep]
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hxST).1.trans (by omega),
      (by omega : c≤p).trans (Finset.mem_Icc.mp hpST).2⟩
  exact hno S hSA (Finset.mem_inter.mp hcST).1

namespace APModels
variable {n c : ℕ} {D : Finset (Finset ℕ)} (M : APModels n c D)

lemma defectTickets_disjoint_total (hsub : ∀ S∈D,S⊆Icc 1 n) :
    Disjoint M.defectTickets M.totalPairs := by
  rw [Finset.disjoint_left]
  intro Q hE hP
  have hgood := M.defectTicket_good hsub hE
  obtain ⟨d,S,hS,r,he,hmatch⟩ := M.totalPair_spec hP
  rw [he] at hgood
  exact hgood hmatch.2.2.2.2.2.2

lemma defectTickets_missing_of_three {p : ℕ} {A : Finset (Finset ℕ)}
    (hcI : c∈Icc 1 n) (hsub : ∀ S∈D,S⊆Icc 1 n)
    (hA3 : 3≤A.card) (hcp : c<p) (hno : ∀ S∈A,c∉S)
    (hp : ∀ S∈A,p∈S) (hpair : ∀ S∈A,∀ T∈A,S≠T→IsInterval (S∩T)) :
    M.defectTickets⊆missingPairs n c A := by
  classical
  intro Q hQ
  have hlink := M.defectTicket_sub_link hcI hsub hQ
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hQ
  let u := c-2*d
  let v := c-d
  have hdist := M.ticket_distance_bound hsub hd
  have hd0 := (M.positive_line_extents hd).1
  have hu : u<c := by dsimp[u];omega
  have hv : v<c := by dsimp[v];omega
  have huone := negative_private hu hcp hno hp hpair
  have hvone := negative_private hv hcp hno hp hpair
  apply Finset.mem_filter.mpr
  refine ⟨hlink,?_⟩
  by_contra hnoB
  have hcover : A⊆A.filter (fun S=>u∈S)∪A.filter (fun S=>v∈S) := by
    intro B hB
    by_contra hh
    simp only [Finset.mem_union,Finset.mem_filter,hB,true_and,not_or] at hh
    apply hnoB
    refine ⟨B,hB,?_⟩
    rw [Finset.disjoint_left]
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact hh.1
    · exact hh.2
  have hcard := Finset.card_le_card hcover
  have hu := Finset.card_union_le (A.filter (fun S=>u∈S)) (A.filter (fun S=>v∈S))
  omega

end APModels

theorem second_no_interval_bound {n c p : ℕ} {F : Finset (Finset ℕ)}
    (hcI : c∈Icc 1 n) (hF : Erdos272.IsArithInterSet n F)
    (hA3 : 3≤(secondAvoiders c F).card) (hcp : c<p)
    (hp : ∀ S∈secondAvoiders c F,p∈S)
    (hpair : ∀ S∈secondAvoiders c F,∀ T∈secondAvoiders c F,
      S≠T→IsInterval (S∩T))
    (hNI : ∀ S∈secondAvoiders c F,¬IsInterval S) :
    F.card≤n.choose 2+1 := by
  classical
  let A := secondAvoiders c F
  let G := secondCentered c F
  let U := commonCore n A
  let Q := missingPairs n c A
  change 3≤A.card at hA3
  have hAF : A⊆F := Finset.filter_subset _ _
  have hGF : G⊆F := Finset.filter_subset _ _
  have hsub : ∀ S∈A,S⊆Icc 1 n :=
    fun S hS=>Finset.mem_powerset.mp (hF.1 (hAF hS))
  have hno : ∀ S∈A,c∉S := fun S hS=>(Finset.mem_filter.mp hS).2
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hcap := second_small_cap hF hAne
  obtain ⟨M,hbudget⟩ := second_centered_ledger hcI hF hcap
    (Finset.filter_subset _ _ : Q⊆linkPairs n c)
    (fun W hW=>missingPairs_forbid hF hAF hno hW)
  have hAPF : secondAP G⊆F := (Finset.filter_subset _ _).trans hGF
  have hAPsub : ∀ S∈secondAP G,S⊆Icc 1 n :=
    fun S hS=>Finset.mem_powerset.mp (hF.1 (hAPF hS))
  have hcAP : ∀ S∈secondAP G,c∈S := fun S hS=>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
  have hAP : ∀ S∈secondAP G,¬IsCrooked S :=
    fun S hS=>(Finset.mem_filter.mp hS).2.2
  let E := M.defectTickets
  let Bad := secondBad c G Q
  have hE : E⊆Q\M.totalPairs := by
    intro W hW
    exact Finset.mem_sdiff.mpr ⟨M.defectTickets_missing_of_three hcI hAPsub hA3 hcp hno hp hpair hW,
      fun hW' => Finset.disjoint_left.mp (M.defectTickets_disjoint_total hAPsub) hW hW'⟩
  have hBadF : Bad⊆F := (Finset.filter_subset _ _).trans hGF
  have hcBad : ∀ S∈Bad,c∈S := fun S hS=>(Finset.mem_filter.mp
    (Finset.mem_filter.mp hS).1).2
  have hw : ∀ S∈Bad,∃ W,IsWitnessPair S c W ∧ W∈Q\M.totalPairs := by
    intro S hS
    obtain ⟨hSG,hLg,hC,hall⟩ := Finset.mem_filter.mp hS
    obtain ⟨W,hW⟩ := exists_witness_pair hC (hcBad S hS)
    exact ⟨W,hW,Finset.mem_sdiff.mpr ⟨hall W hW,
      M.witness_outside_AP_pool hF hAPF hcAP hAP (hBadF hS) (hcBad S hS) hC hW⟩⟩
  have hT := second_ticket_ledger hF hBadF hcBad hE (fun W hW=>M.defectTicket_good hAPsub hW) hw
  have hD := M.positive_total_defect_le
  change (secondAP G).card≤M.totalPairs.card+M.positiveLines.card at hD
  have hEcard := M.defectTickets_card hAPsub
  have hA := noninterval_avoiders_le_omission (by omega : 2≤A.card) hsub hno hp hpair hNI
  have hO := omitted_core_card_sum hcI hAne hno
  have hpart := second_partition c F
  have hunion : (M.totalPairs∪Q).card=M.totalPairs.card+(Q\M.totalPairs).card := by
    have he : M.totalPairs∪(Q\M.totalPairs)=M.totalPairs∪Q := by ext x;simp;try tauto
    have hd : Disjoint M.totalPairs (Q\M.totalPairs) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      exact (Finset.mem_sdiff.mp hx').2 hx
    rw [←he,Finset.card_union_of_disjoint hd]
  have hbase := baseline_eq ((Finset.mem_Icc.mp hcI).1.trans (Finset.mem_Icc.mp hcI).2)
  change A.card≤(omittedPoints n c A).card at hA
  change U.card+(omittedPoints n c A).card=n-1 at hO
  change G.card+A.card=F.card at hpart
  change Bad.card+E.card≤(Q\M.totalPairs).card at hT
  change G.card+(M.totalPairs∪Q).card≤U.card+(n-1).choose 2+(secondAP G).card+Bad.card at hbudget
  rw [hunion] at hbudget
  change E.card=M.positiveLines.card at hEcard
  omega

end Erdos272Eventual
