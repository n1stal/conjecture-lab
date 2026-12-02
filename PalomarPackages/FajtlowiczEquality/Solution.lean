module
public import FajtForward
public import FajtPartitionCounts
@[expose] public section
namespace Fajtlowicz
open scoped BigOperators
universe fajtU
variable {V:Type fajtU} [hF : Fintype V] [hD : DecidableEq V] [hN : Nonempty V]

theorem clique_family_tight (G:SimpleGraph V) [hG : DecidableRel G.Adj]
    (h:CliqueFamily G) : Tight G := by
  obtain ⟨P,w,hw,H,hP⟩ := h
  have hα : alpha G=P.card*1 := by
    apply H.alpha_eq
    · intro S hS I hIS hi
      by_contra! hn
      obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hn
      exact hi a ha b hb ((hP S hS).2 a (hIS ha) b (hIS hb) hab)
    · intro S hS
      obtain ⟨a,ha⟩ := H.nonempty S hS
      exact ⟨{a},by simpa using ha,independent_single a,by simp⟩
  have hω : omega G=w := by
    apply H.omega_eq
    · intro S hS C hCS _
      exact (Finset.card_le_card hCS).trans_eq (hP S hS).1
    · intro S hS
      exact ⟨S,Finset.Subset.refl _,(hP S hS).2,(hP S hS).1⟩
  have hd : maxDegree G=w-1 := by
    apply maxDegree_of_regular
    intro a
    obtain ⟨S,hS,ha⟩ := H.exists_block a
    have hno : ∀b∉S,¬G.Adj a b := by
      intro b hb
      obtain ⟨T,hT,hbT⟩ := H.exists_block b
      exact H.noedge S hS T hT (fun he=>hb (he ▸ hbT)) a ha b hbT
    have hni : pairNon G S a=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro b hb
      obtain ⟨hbs,hba,hnb⟩ := Finset.mem_filter.mp hb
      exact hnb ((hP S hS).2 a ha b hbs hba.symm)
    have hi := block_degree_identity G ha hno
    rw [hni,Finset.card_empty,(hP S hS).1] at hi
    omega
  have hn : Fintype.card V=P.card*w := H.order fun S hS=>(hP S hS).1
  unfold Tight
  rw [hα,hω,hd,hn,mul_one,show w-1+w+1=2*w by omega]
  simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem pair_family_tight (G:SimpleGraph V) [hG : DecidableRel G.Adj]
    (h:PairFamily G) : Tight G := by
  obtain ⟨P,N,w,hw,hN,H,hP⟩ := h
  have hα : alpha G=P.card*2 := H.alpha_eq
    (fun S hS=>(hP S hS).2.2.1) (fun S hS=>(hP S hS).2.2.2.1)
  have hω : omega G=w := H.omega_eq
    (fun S hS=>(hP S hS).2.2.2.2.1) (fun S hS=>(hP S hS).2.2.2.2.2)
  have hd : maxDegree G=N-w-1 := by
    apply maxDegree_of_regular
    intro a
    obtain ⟨S,hS,ha⟩ := H.exists_block a
    have hno : ∀b∉S,¬G.Adj a b := by
      intro b hb
      obtain ⟨T,hT,hbT⟩ := H.exists_block b
      exact H.noedge S hS T hT (fun he=>hb (he ▸ hbT)) a ha b hbT
    have hi := block_degree_identity G ha hno
    rw [(hP S hS).2.1 a ha,(hP S hS).1] at hi
    omega
  have hn : Fintype.card V=P.card*N := H.order fun S hS=>(hP S hS).1
  unfold Tight
  rw [hα,hω,hd,hn,show N-w-1+w+1=N by omega]
  simp [Nat.mul_assoc,Nat.mul_comm]

/-- Full equality characterization for Fajtlowicz's independence bound, as
asked in Abiad–Kumar–Pragada §7 (Remark 3.2). All graph orders, all graphs. -/
theorem fajtlowicz_equality_classification (G:SimpleGraph V) [hG : DecidableRel G.Adj] :
    Tight G ↔ Classified G :=
  ⟨tight_classified,fun h=>h.elim (clique_family_tight G) (pair_family_tight G)⟩

#print axioms fajtlowicz_equality_classification
end Fajtlowicz
