module
public import FajtClassifyModel
@[expose] public section
namespace Fajtlowicz
open scoped BigOperators
variable {V:Type*} [Fintype V] [DecidableEq V]
variable {G:SimpleGraph V} {P:Finset (Finset V)}

theorem GraphPartition.exists_block (H:GraphPartition G P) (a:V) : ∃S∈P,a∈S := by
  have ha : a∈P.biUnion id := by rw [H.cover]; simp
  exact Finset.mem_biUnion.mp ha

theorem GraphPartition.order (H:GraphPartition G P) {N:ℕ}
    (hc:∀ S∈P,S.card=N) : Fintype.card V=P.card*N := by
  have h := Finset.card_biUnion H.disjoint
  rw [H.cover] at h
  change Fintype.card V=∑ S∈P,(id S).card at h
  calc
    Fintype.card V=∑ S∈P,S.card := h
    _=∑ S∈P,N := Finset.sum_congr rfl hc
    _=_ := by simp

theorem GraphPartition.alpha_eq (H:GraphPartition G P) {k:ℕ}
    (hupper:∀S∈P,∀ I:Finset V,I⊆S→Independent G I→I.card≤k)
    (hlower:∀S∈P,∃ I:Finset V,I⊆S∧Independent G I∧I.card=k) :
    alpha G=P.card*k := by
  classical
  apply le_antisymm
  · obtain ⟨U,hU,hUcard⟩ := maxInd_exists G
    have he : U=P.biUnion (fun S=>S∩U) := by
      ext a
      constructor
      · intro ha
        obtain ⟨S,hS,haS⟩ := H.exists_block a
        exact Finset.mem_biUnion.mpr ⟨S,hS,Finset.mem_inter.mpr ⟨haS,ha⟩⟩
      · intro ha
        obtain ⟨S,hS,haS⟩ := Finset.mem_biUnion.mp ha
        exact (Finset.mem_inter.mp haS).2
    have hdis : (P:Set (Finset V)).PairwiseDisjoint (fun S=>S∩U) := by
      intro S hS T hT hne
      exact (H.disjoint hS hT hne).mono Finset.inter_subset_left Finset.inter_subset_left
    have hcard : U.card=∑ S∈P,(S∩U).card := by
      conv_lhs=>rw [he]
      exact Finset.card_biUnion hdis
    rw [←hUcard,hcard]
    calc
      ∑ S∈P,(S∩U).card≤∑ S∈P,k := Finset.sum_le_sum
        (fun S hS=>hupper S hS _ Finset.inter_subset_left
          (independent_subset hU.1 Finset.inter_subset_right))
      _=_ := by simp
  · have hx : ∀S:P,∃ I:Finset V,I⊆S.val∧Independent G I∧I.card=k :=
      fun S=>hlower S.val S.property
    choose I hIS hIind hIcard using hx
    let U:=Finset.univ.biUnion I
    have hi : Independent G U := by
      intro a ha b hb
      obtain ⟨S,_,haS⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨T,_,hbT⟩ := Finset.mem_biUnion.mp hb
      by_cases he:S=T
      · subst T; exact hIind S a haS b hbT
      · exact H.noedge S.val S.property T.val T.property
          (fun h=>he (Subtype.ext h)) a (hIS S haS) b (hIS T hbT)
    have hdis : ((Finset.univ:Finset P):Set P).PairwiseDisjoint I := by
      intro S _ T _ hne
      exact (H.disjoint S.property T.property (fun h=>hne (Subtype.ext h))).mono
        (hIS S) (hIS T)
    have hcard : U.card=P.card*k := by
      unfold U
      rw [Finset.card_biUnion hdis]
      simp [hIcard]
    rw [←hcard]
    exact indep_card_le G hi

variable [Nonempty V]

theorem GraphPartition.ne (H:GraphPartition G P) : P.Nonempty := by
  obtain ⟨a⟩ := ‹Nonempty V›
  obtain ⟨S,hS,_⟩ := H.exists_block a
  exact ⟨S,hS⟩

theorem GraphPartition.omega_eq (H:GraphPartition G P) {w:ℕ}
    (hupper:∀S∈P,∀ C:Finset V,C⊆S→Clique G C→C.card≤w)
    (hlower:∀S∈P,∃ C:Finset V,C⊆S∧Clique G C∧C.card=w) :
    omega G=w := by
  classical
  apply le_antisymm
  · unfold omega
    apply Finset.sup_le
    intro C hC
    have hc := (Finset.mem_filter.mp hC).2
    by_cases hne:C.Nonempty
    · obtain ⟨a,ha⟩ := hne
      obtain ⟨S,hS,haS⟩ := H.exists_block a
      apply hupper S hS C _ hc
      intro b hb
      by_contra hnot
      obtain ⟨T,hT,hbT⟩ := H.exists_block b
      have hST:S≠T := fun he=>hnot (he ▸ hbT)
      have hab:a≠b := fun he=>hnot (he ▸ haS)
      exact H.noedge S hS T hT hST a haS b hbT (hc a ha b hb hab)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  · obtain ⟨S,hS⟩ := H.ne
    obtain ⟨C,_,hc,hC⟩ := hlower S hS
    rw [←hC]
    exact clique_card_le G hc

variable [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem maxDegree_of_regular {d:ℕ} (h:∀a:V,degree G a=d) :
    maxDegree G=d := by
  apply le_antisymm
  · apply Finset.sup_le
    intro a _
    exact (h a).le
  · obtain ⟨a⟩ := ‹Nonempty V›
    exact (h a).symm.le.trans (degree_le_max G a)

end Fajtlowicz
