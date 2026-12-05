module
public import EH1962P1Sequence
public import EH1962Cesaro

@[expose] public section
noncomputable section
namespace ErdosHanani1962.P1Param
open Filter Finset
open scoped BigOperators Classical Topology

theorem partial_abs_le_sum (p : P1Param) {ε : ℕ→ℝ} (hs : Signed ε)
    {u v : ℕ} (huv : u≤v) :
    |partialSum p.seq ε v-partialSum p.seq ε u| ≤ ∑ k ∈ Finset.Ioc u v,p.seq k := by
  rw [partial_sub (a:=p.seq) (ε:=ε) huv]
  calc
    _ ≤ ∑ k ∈ Finset.Ioc u v,|ε k*p.seq k| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk1 : 1≤k := by have := (Finset.mem_Ioc.mp hk).1; omega
      have ha : 0≤p.seq k := (le_trans (by norm_num) (p.seq_ge_one k))
      rcases hs k hk1 with he|he <;> simp [he,abs_of_nonneg ha]

theorem unit_partial_bound (p : P1Param) {ε : ℕ→ℝ} (hs : Signed ε)
    {u v : ℕ} (huv : u≤v) (hunit : ∀ k : ℕ,u<k→k≤v→p.seq k=1) :
    |partialSum p.seq ε v-partialSum p.seq ε u| ≤ ((v-u : ℕ):ℝ) := by
  calc
    _ ≤ ∑ k ∈ Finset.Ioc u v,p.seq k := p.partial_abs_le_sum hs huv
    _ = ∑ k ∈ Finset.Ioc u v,(1:ℝ) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact hunit k (Finset.mem_Ioc.mp hk).1 (Finset.mem_Ioc.mp hk).2
    _ = _ := by rw [Finset.sum_const,Nat.card_Ioc,nsmul_eq_mul,mul_one]

theorem center_lt_pad_sq (p : P1Param) (j : ℕ) :
    p.center j < (p.pad j)^2 := by
  have hj : j < p.D^j := Nat.lt_pow_self p.D_one_lt
  have hj' : j<p.D^(2*j) := hj.trans_le
    (Nat.pow_le_pow_right p.D_pos (by omega))
  unfold center pad
  rw [← pow_mul,show 7*j*2=12*j+2*j by omega,pow_add]
  rw [mul_comm j]
  exact Nat.mul_lt_mul_of_pos_left hj' (Nat.pow_pos p.D_pos)

private theorem unit_interval_deviation {s : ℕ→ℝ} {L b : ℝ}
    {m : ℕ} {I : Finset ℕ} (hm : I.card=m) (hb : 2*(m:ℝ)≤|b-L|)
    (hclose : ∀ k∈I,|s k-b|≤(m:ℝ)) :
    (m:ℝ)^2≤|∑ k∈I,(s k-L)| := by
  by_cases hpos : 0≤b-L
  · have hb' : 2*(m:ℝ)≤b-L := by simpa only [abs_of_nonneg hpos] using hb
    have hpoint : ∀ k∈I,(m:ℝ)≤s k-L := by
      intro k hk
      have hl := (abs_le.mp (hclose k hk)).1
      linarith
    have hsum := Finset.sum_le_sum hpoint
    rw [Finset.sum_const,nsmul_eq_mul,hm] at hsum
    exact (by simpa only [pow_two] using hsum :
      (m:ℝ)^2≤∑ k∈I,(s k-L)).trans (le_abs_self _)
  · have hneg : b-L≤0 := le_of_lt (lt_of_not_ge hpos)
    have hb' : 2*(m:ℝ)≤-(b-L) := by simpa only [abs_of_nonpos hneg] using hb
    have hpoint : ∀ k∈I,s k-L≤-(m:ℝ) := by
      intro k hk
      have hu := (abs_le.mp (hclose k hk)).2
      linarith
    have hsum := Finset.sum_le_sum hpoint
    rw [Finset.sum_const,nsmul_eq_mul,hm] at hsum
    have ha := neg_le_abs (∑ k∈I,(s k-L))
    nlinarith only [hsum,ha]

/-- The adjacent unit plateaux force both cluster endpoint deviations
to be negligible on every focused group scale, assuming a genuine
Cesàro limit of the original signed partial sums. -/
theorem endpoint_eventual (p : P1Param) {ε : ℕ→ℝ} {L : ℝ}
    (hs : Signed ε) (hc : Tendsto (cesaro p.seq ε) atTop (𝓝 L)) :
    ∀ᶠ j : ℕ in atTop, 1≤j ∧
      |partialSum p.seq ε (p.center j-1)-L| < 2*(p.pad j:ℝ) ∧
      |partialSum p.seq ε (p.clusterEnd j)-L| < 2*(p.pad j:ℝ) := by
  obtain ⟨M,hM⟩ := cesaro_small_interval hc (δ:=1) (by norm_num)
  filter_upwards [eventually_ge_atTop (M+2)] with j hj
  have hj1 : 1≤j := by omega
  have hpad := p.pad_pos j
  have hjlo := p.center_sub_pad_ge_index hj1
  have hE := p.clusterEnd_ge_center j
  have hEhi := p.clusterEnd_add_pad_le_two_center hj1
  have hN := p.center_ge_index j
  have hNm := p.twice_pad_le_center hj1
  have hpows : (p.center j:ℝ)<(p.pad j:ℝ)^2 := by
    exact_mod_cast p.center_lt_pad_sq j
  refine ⟨hj1,?_,?_⟩
  · by_contra h
    have hdev : 2*(p.pad j:ℝ)≤|partialSum p.seq ε (p.center j-1)-L| := le_of_not_gt h
    have hcard : (Finset.Icc (p.center j-p.pad j) (p.center j-1)).card = p.pad j := by
      rw [Nat.card_Icc]
      omega
    have hclose : ∀ k∈Finset.Icc (p.center j-p.pad j) (p.center j-1),
        |partialSum p.seq ε k-partialSum p.seq ε (p.center j-1)|≤(p.pad j:ℝ) := by
      intro k hk
      obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hk
      have hu := p.unit_partial_bound hs hhi
        (fun i hik hi => p.seq_before hj1 (by omega : p.center j-p.pad j ≤ i)
          (by omega : i < p.center j))
      rw [abs_sub_comm]
      exact hu.trans (by exact_mod_cast (show p.center j-1-k≤p.pad j by omega))
    have hlarge := unit_interval_deviation hcard hdev hclose
    have hsmall := hM (p.center j-p.pad j) (p.center j-1) (p.center j)
      (by omega) (by omega) (by omega) (by omega)
    rw [one_mul] at hsmall
    linarith
  · by_contra h
    have hdev : 2*(p.pad j:ℝ)≤|partialSum p.seq ε (p.clusterEnd j)-L| := le_of_not_gt h
    have hcard : (Finset.Icc (p.clusterEnd j+1) (p.clusterEnd j+p.pad j)).card = p.pad j := by
      rw [Nat.card_Icc]
      omega
    have hclose : ∀ k∈Finset.Icc (p.clusterEnd j+1) (p.clusterEnd j+p.pad j),
        |partialSum p.seq ε k-partialSum p.seq ε (p.clusterEnd j)|≤(p.pad j:ℝ) := by
      intro k hk
      obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hk
      have hu := p.unit_partial_bound hs (show p.clusterEnd j≤k by omega)
        (fun i hik hi => p.seq_after hj1 hik (by omega : i≤p.clusterEnd j+p.pad j))
      exact hu.trans (by exact_mod_cast (show k-p.clusterEnd j≤p.pad j by omega))
    have hlarge := unit_interval_deviation hcard hdev hclose
    have hsmall := hM (p.clusterEnd j+1) (p.clusterEnd j+p.pad j) (p.center j)
      (by omega) (by omega) (by omega) hEhi
    rw [one_mul] at hsmall
    linarith

end ErdosHanani1962.P1Param

