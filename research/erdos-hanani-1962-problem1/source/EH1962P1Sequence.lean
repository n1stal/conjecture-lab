module
public import EH1962P1Schedule

@[expose] public section
noncomputable section
namespace ErdosHanani1962.P1Param
open Filter Finset
open scoped BigOperators Classical Topology

/-- Literal positive sequence on all natural indices. The two startup
weights and each group are read from the disjoint integer schedule;
all other indices carry unit weight. -/
noncomputable def seq (p : P1Param) (n : ℕ) : ℝ :=
  if h : ∃ j : ℕ, 1≤j ∧ n=p.center j then
    (1+p.lam)*(p.scale h.choose 0:ℝ)
  else if h : ∃ j : ℕ, 1≤j ∧ n=p.center j+1 then
    (p.scale h.choose 0:ℝ)
  else if h : ∃ z : ℕ×ℕ, p.GroupAt z.1 z.2 n then
    (p.scale h.choose.1 h.choose.2:ℝ)
  else 1

theorem seq_start (p : P1Param) {j : ℕ} (hj : 1≤j) :
    p.seq (p.center j) = (1+p.lam)*(p.scale j 0:ℝ) := by
  unfold seq
  have h : ∃ k : ℕ, 1≤k ∧ p.center j=p.center k := ⟨j,hj,rfl⟩
  rw [dite_eq_left h]
  have he := h.choose_spec.2
  rw [← p.center_strictMono.injective he]

theorem seq_second (p : P1Param) {j : ℕ} (hj : 1≤j) :
    p.seq (p.center j+1) = (p.scale j 0:ℝ) := by
  unfold seq
  have hn0 : ¬ ∃ k : ℕ, 1≤k ∧ p.center j+1=p.center k := by
    rintro ⟨k,hk,he⟩
    have hc : p.ClusterAt k (p.center j+1) := by rw [he]; exact p.cluster_start hk
    have he' := p.clusterAt_unique (p.cluster_second hj) hc
    subst k
    omega
  rw [dite_eq_right hn0]
  have h : ∃ k : ℕ, 1≤k ∧ p.center j+1=p.center k+1 := ⟨j,hj,rfl⟩
  rw [dite_eq_left h]
  have he := h.choose_spec.2
  have he' : p.center j=p.center h.choose := by omega
  rw [← p.center_strictMono.injective he']

theorem seq_group (p : P1Param) {j i n : ℕ} (h : p.GroupAt j i n) :
    p.seq n = (p.scale j i:ℝ) := by
  have hc := p.groupAt_cluster h
  have hge := p.groupStart_ge_center_add_two j i
  have hnlo := h.2.2.2.1
  have hn0 : ¬ ∃ k : ℕ, 1≤k ∧ n=p.center k := by
    rintro ⟨k,hk,he⟩
    have hk' : p.ClusterAt k n := by rw [he]; exact p.cluster_start hk
    have he' := p.clusterAt_unique hc hk'
    subst k
    omega
  have hn1 : ¬ ∃ k : ℕ, 1≤k ∧ n=p.center k+1 := by
    rintro ⟨k,hk,he⟩
    have hk' : p.ClusterAt k n := by rw [he]; exact p.cluster_second hk
    have he' := p.clusterAt_unique hc hk'
    subst k
    omega
  unfold seq
  rw [dite_eq_right hn0,dite_eq_right hn1]
  have hg : ∃ z : ℕ×ℕ, p.GroupAt z.1 z.2 n := ⟨(j,i),h⟩
  rw [dite_eq_left hg]
  obtain ⟨hj,hi⟩ := p.GroupAt_unique hg.choose_spec h
  rw [hj,hi]

theorem seq_eq_one_of_not_spike (p : P1Param) {n : ℕ}
    (h0 : ∀ j,1≤j→n≠p.center j)
    (h1 : ∀ j,1≤j→n≠p.center j+1)
    (hg : ∀ j i,¬p.GroupAt j i n) : p.seq n=1 := by
  unfold seq
  rw [dite_eq_right (by rintro ⟨j,hj,he⟩; exact h0 j hj he),
      dite_eq_right (by rintro ⟨j,hj,he⟩; exact h1 j hj he),
      dite_eq_right (by rintro ⟨⟨j,i⟩,he⟩; exact hg j i he)]

theorem seq_ge_one (p : P1Param) (n : ℕ) : 1 ≤ p.seq n := by
  unfold seq
  split_ifs with h0 h1 h2
  · have hp : (1:ℝ) ≤ (p.scale h0.choose 0:ℝ) := by
      exact_mod_cast (show 1≤p.scale h0.choose 0 by have := p.scale_pos h0.choose 0; omega)
    have hlam := p.lam_pos
    have hh := mul_le_mul_of_nonneg_right
      (show (1:ℝ)≤1+p.lam by linarith) (show (0:ℝ)≤(p.scale h0.choose 0:ℝ) by positivity)
    linarith
  · exact_mod_cast (show 1≤p.scale h1.choose 0 by have := p.scale_pos h1.choose 0; omega)
  · exact_mod_cast (show 1≤p.scale h2.choose.1 h2.choose.2 by have := p.scale_pos h2.choose.1 h2.choose.2; omega)
  · rfl

theorem seq_divergent (p : P1Param) : Divergent p.seq :=
  divergent_of_ge_one (fun n _ => p.seq_ge_one n)

theorem seq_of_no_cluster (p : P1Param) {n : ℕ}
    (hn : ∀ j,¬p.ClusterAt j n) : p.seq n=1 := by
  apply p.seq_eq_one_of_not_spike
  · intro j hj he
    exact hn j (he.symm ▸ p.cluster_start hj)
  · intro j hj he
    exact hn j (he.symm ▸ p.cluster_second hj)
  · intro j i hg
    exact hn j (p.groupAt_cluster hg)

theorem seq_before (p : P1Param) {j : ℕ} (hj : 1≤j) {n : ℕ}
    (hlo : p.center j-p.pad j≤n) (hhi : n<p.center j) : p.seq n=1 := by
  apply p.seq_of_no_cluster
  intro k hk
  have hup := p.clusterEnd_ge_center j
  have he := p.padded_only_cluster hj hlo (show n≤p.clusterEnd j+p.pad j by omega) hk
  subst k
  exact (not_le_of_gt hhi) hk.2.1

theorem seq_after (p : P1Param) {j : ℕ} (hj : 1≤j) {n : ℕ}
    (hlo : p.clusterEnd j<n) (hhi : n≤p.clusterEnd j+p.pad j) : p.seq n=1 := by
  apply p.seq_of_no_cluster
  intro k hk
  have hup := p.clusterEnd_ge_center j
  have he := p.padded_only_cluster hj (show p.center j-p.pad j≤n by omega) hhi hk
  subst k
  exact (not_le_of_gt hlo) hk.2.2

theorem seq_gap (p : P1Param) {j i : ℕ} (hj : 1≤j) (hi : 1≤ i) (hij : i≤j)
    {n : ℕ} (hlo : p.groupEnd j i<n) (hhi : n≤p.groupEnd j i+p.gap j i) :
    p.seq n=1 := by
  have hge := p.groupStart_ge_center_add_two j i
  have hEnd := p.groupStart_le_end j i
  have hnext := p.groupEnd_gap_add_one (j:=j) hi
  have hmono := p.groupStart_le (j:=j) (show i+1≤6*j by omega)
  have hEnd' := p.groupStart_le_end j (6*j)
  have hc : p.ClusterAt j n := ⟨hj,by omega,by unfold clusterEnd; omega⟩
  apply p.seq_eq_one_of_not_spike
  · intro k hk he
    have hkc : p.ClusterAt k n := by rw [he]; exact p.cluster_start hk
    have he' := p.clusterAt_unique hc hkc
    subst k
    omega
  · intro k hk he
    have hkc : p.ClusterAt k n := by rw [he]; exact p.cluster_second hk
    have he' := p.clusterAt_unique hc hkc
    subst k
    omega
  · intro k l hg
    have he := p.clusterAt_unique hc (p.groupAt_cluster hg)
    subst k
    obtain ⟨_,hl,hl6,hll,hlu⟩ := hg
    by_cases hl' : l≤ i
    · have h := p.groupEnd_le (j:=j) hl'
      omega
    · have h := p.groupStart_le (j:=j) (show i+1≤l by omega)
      omega

end ErdosHanani1962.P1Param

