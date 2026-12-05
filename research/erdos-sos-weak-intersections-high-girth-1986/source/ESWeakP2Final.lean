module
public import ESWeakP2Join
public import ESWeakP2EvenNoise
public import ESWeakP2EvenGeometry
public import ESWeakP2SetFamily

@[expose] public section
namespace ErdosSos1986.P2
open Finset
open scoped Pointwise BigOperators Classical

/-- No four-cycle as a subgraph; chords are allowed in the forbidden configuration. -/
def FourCycleFree {n:ℕ}(G:SimpleGraph (Fin n)):Prop :=
  ¬∃a b c d:Fin n,a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a

theorem codegree_of_fourCycleFree {n:ℕ}{G:SimpleGraph (Fin n)}
    (h:FourCycleFree G) :
    ∀u v:Fin n,u≠v→(codegPool G u v).card≤1 := by
  classical
  intro u v huv
  apply Finset.card_le_one.mpr
  intro b hb d hd
  by_contra hbd
  obtain ⟨hub,hvb⟩:G.Adj u b∧G.Adj v b:=(mem_filter.mp hb).2
  obtain ⟨hud,hvd⟩:G.Adj u d∧G.Adj v d:=(mem_filter.mp hd).2
  exact h ⟨u,b,v,d,hub.ne,huv,hud.ne,hvb.symm.ne,hbd,hvd.ne,
    hub,hvb.symm,hvd,hud.symm⟩

theorem fourCycleFree_noise {n:ℕ}{G:SimpleGraph (Fin n)} (hG:FourCycleFree G)
    (p:Fin n→ℚ)(hp:∀i,0≤p i∧p i≤1)(hK:(∑i,(p i)^2)≤noiseK):
    probNoise p (fun y=>y∉sumPower (indMasks G) 3)<noiseH := by
  have hbad:=evenCycle_prob_one_lt (codegree_of_fourCycleFree hG) p hp (by simpa [noiseK] using hK)
  have hsub:probNoise p (fun y=>y∉sumPower (indMasks G) 3)≤probNoise p (EvenCycleIn G):=by
    unfold probNoise
    apply Finset.sum_le_sum
    intro y _
    by_cases hy:y∈sumPower (indMasks G) 3
    · rw [ite_eq_right (not_not_intro hy)]
      split
      · exact noiseMass_nonneg hp y
      · exact le_rfl
    · have hn:y∉threeInd G:=by simpa [threeInd,sumPower_three] using hy
      have hcy:=notMem_threeInd_evenCycleIn hn
      rw [ite_eq_left hy,ite_eq_left hcy]
  exact lt_of_le_of_lt hsub (by simpa [noiseH] using hbad)

/-- A dimension-independent explicit gap for actual weak-intersection
families on every four-cycle-free graph. -/
theorem fourCycleFree_weak_gap {n:ℕ}(hn:2≤n)
    (G:SimpleGraph (Fin n))(hG:FourCycleFree G)
    (F:Finset (Bits n))(hF:Weak G F) :
    density F≤1/2-(1/10^21:ℚ) := by
  by_cases hcard:2≤F.card
  · exact finite_half_gap_from_noise hn (indMasks G) F
      (zero_mem_indMasks G) (single_mem_indMasks G) (weak_sumset_disjoint hF hcard)
      (fourCycleFree_noise hG)
  · have hm:F.card≤1:=by omega
    have hnq:(4:ℚ)≤(2:ℚ)^n:=by
      have hh:(2:ℕ)^2≤2^n:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hn
      exact_mod_cast hh
    unfold density
    apply (div_le_iff₀ (by positivity)).2
    have hq:(F.card:ℚ)≤1:=by exact_mod_cast hm
    norm_num
    linarith

/-- The same theorem in the literal language of finite vertex subsets and
ordinary common intersections, with distinct-pair hypothesis as in 1986. -/
theorem weak_fourCycleFree_actual_sets {n:ℕ}(hn:2≤n)
    (G:SimpleGraph (Fin n))(hG:FourCycleFree G)
    (F:Finset (Finset (Fin n)))
    (hF:∀ A∈F,∀ B∈F,A≠B→∃i j:Fin n,G.Adj i j ∧ i∈A∩B ∧ j∈A∩B):
    (F.card:ℚ)≤(1/2-(1/10^21:ℚ))*(2:ℚ)^n := by
  classical
  let M:=F.map (setBitsEquiv n).toEmbedding
  have hW:WeakSetFamily G F:=by
    intro A hA B hB hAB
    obtain ⟨i,j,hij,hi,hj⟩:=hF A hA B hB hAB
    exact ⟨i,hi,j,hj,hij⟩
  have hM:Weak G M:=weak_iff_weakSetFamily.mpr hW
  have hc:M.card=F.card:=card_map _
  have hh:=fourCycleFree_weak_gap hn G hG M hM
  unfold density at hh
  rw [hc] at hh
  exact (div_le_iff₀ (by positivity)).mp hh

/-- The explicit stronger near-half/high-girth question in Erdős--Sós
1986 Problem 2 is false for every nonvacuous ground size. -/
theorem high_girth_second_clause_gap :
    ∃δ:ℚ,0<δ ∧ ∀n:ℕ,2≤n→∀G:SimpleGraph (Fin n),FourCycleFree G→
      ∀F:Finset (Finset (Fin n)),
      (∀A∈F,∀B∈F,A≠B→∃i j:Fin n,G.Adj i j ∧ i∈A∩B ∧ j∈A∩B)→
      (F.card:ℚ)≤(1/2-δ)*(2:ℚ)^n := by
  refine ⟨1/10^21,by norm_num,?_⟩
  intro n hn G hG F hF
  exact weak_fourCycleFree_actual_sets hn G hG F hF

#print axioms fourCycleFree_weak_gap
#print axioms weak_fourCycleFree_actual_sets
#print axioms high_girth_second_clause_gap

end ErdosSos1986.P2
