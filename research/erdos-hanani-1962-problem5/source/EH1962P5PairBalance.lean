module
public import EH1962P5PairCore
public import EH1962Cesaro

@[expose] public section
noncomputable section
namespace ErdosHanani1962
open Filter Finset
open scoped BigOperators Classical Topology

private theorem square_gap_before {j l : ℕ} (hj : 4≤j) (hl : l<j) :
    l*l+1 < j*j-j := by
  have hsq : l*l≤(j-1)*(j-1) := Nat.mul_self_le_mul_self (by omega)
  have hp : (j-1)*(j-1)+1+j < j*j := by
    rcases j with _|r
    · omega
    · simp only [Nat.succ_sub_one] at *
      nlinarith only [hj]
  omega

private theorem before_zero (δ : ℕ→ℝ) {j t : ℕ} (hj : PairLabel j)
    (hlo : j*j-j≤t) (hhi : t<j*j) : pairSeries δ t=0 := by
  apply pairSeries_off δ
  intro l hl
  by_cases hlt : l<j
  · have hg := square_gap_before (pairLabel_ge_four hj) hlt
    omega
  · have hs : j*j≤l*l := Nat.mul_self_le_mul_self (by omega)
    omega

private theorem after_zero (δ : ℕ→ℝ) {j t : ℕ} (_hj : PairLabel j)
    (hlo : j*j+1<t) (hhi : t≤j*j+j) : pairSeries δ t=0 := by
  apply pairSeries_off δ
  intro l hl
  by_cases hle : l≤j
  · have hs : l*l≤j*j := Nat.mul_self_le_mul_self hle
    omega
  · have hs : (j+1)*(j+1)≤l*l := Nat.mul_self_le_mul_self (by omega)
    have hg : j*j+j < (j+1)*(j+1) := by nlinarith
    omega

private theorem before_partial (δ ε : ℕ→ℝ) {j k : ℕ} (hj : PairLabel j)
    (hk : k∈Finset.Icc (j*j-j) (j*j-1)) :
    partialSum (pairSeries δ) ε k = partialSum (pairSeries δ) ε (j*j-1) := by
  have h := Finset.mem_Icc.mp hk
  have hd := partial_sub (a:=pairSeries δ) (ε:=ε) h.2
  have hz : (∑ t ∈ Finset.Ioc k (j*j-1), ε t * pairSeries δ t)=0 := by
    apply Finset.sum_eq_zero
    intro t ht
    have ht' := Finset.mem_Ioc.mp ht
    have hf := before_zero δ hj (t:=t) (by omega) (by omega)
    rw [hf,mul_zero]
  rw [hz] at hd
  linarith only [hd]

private theorem after_partial (δ ε : ℕ→ℝ) {j k : ℕ} (hj : PairLabel j)
    (hk : k∈Finset.Icc (j*j+1) (j*j+j)) :
    partialSum (pairSeries δ) ε k = partialSum (pairSeries δ) ε (j*j+1) := by
  have h := Finset.mem_Icc.mp hk
  have hd := partial_sub (a:=pairSeries δ) (ε:=ε) h.1
  have hz : (∑ t ∈ Finset.Ioc (j*j+1) k, ε t * pairSeries δ t)=0 := by
    apply Finset.sum_eq_zero
    intro t ht
    have ht' := Finset.mem_Ioc.mp ht
    have hf := after_zero δ hj (t:=t) ht'.1 (ht'.2.trans h.2)
    rw [hf,mul_zero]
  rw [hz] at hd
  linarith only [hd]

private theorem endpoint_bound {g : ℕ→ℝ} {S : ℝ} {u v j : ℕ}
    (hj : 0<j) (hc : (Finset.Icc u v).card=j)
    (hconst : ∀ k∈Finset.Icc u v, g k=S)
    (hsmall : |∑ k ∈ Finset.Icc u v, g k| ≤ (1/8:ℝ)*((j*j:ℕ):ℝ)) :
    |S| ≤ (j:ℝ)/8 := by
  have hsum : (∑ k ∈ Finset.Icc u v,g k)=(j:ℝ)*S := by
    calc
      _ = ∑ _k ∈ Finset.Icc u v,S := Finset.sum_congr rfl hconst
      _ = _ := by rw [Finset.sum_const,hc,nsmul_eq_mul]
  have hjr : (0:ℝ)<j := by exact_mod_cast hj
  rw [hsum,abs_mul,abs_of_nonneg hjr.le,Nat.cast_mul] at hsmall
  refine le_of_mul_le_mul_left ?_ hjr
  calc
    _ ≤ (1/8:ℝ)*((j:ℝ)*(j:ℝ)) := hsmall
    _ = _ := by ring

/-- If a signed pair series has any finite Cesàro limit, only finitely many
label pairs can have equal, rather than opposite, signs. -/
theorem opposite_eventually {δ ε : ℕ→ℝ} (hε : Signed ε)
    (hδ : ∀ j, |δ j|≤1) {L : ℝ}
    (hconv : Tendsto (cesaro (pairSeries δ) ε) atTop (𝓝 L)) :
    ∃ N : ℕ, ∀ j ≥ N, PairLabel j →
      ε (j*j) = - ε (j*j+1) := by
  obtain ⟨M,hM⟩ := cesaro_small_interval hconv (δ:=1/8) (by norm_num)
  refine ⟨M+4,?_⟩
  intro j hjM hj
  have hj4 : 4≤j := pairLabel_ge_four hj
  have hmul : 4*j≤j*j := Nat.mul_le_mul_right j hj4
  have hjr : (4:ℝ)≤j := by exact_mod_cast hj4
  have hpre := hM (j*j-j) (j*j-1) (j*j)
    (by omega) (by omega) (by omega) (by omega)
  have hpost := hM (j*j+1) (j*j+j) (j*j)
    (by omega) (by omega) (by omega) (by omega)
  have hcpre : (Finset.Icc (j*j-j) (j*j-1)).card=j := by
    rw [Nat.card_Icc]
    omega
  have hcpost : (Finset.Icc (j*j+1) (j*j+j)).card=j := by
    rw [Nat.card_Icc]
    omega
  have hbpre : |partialSum (pairSeries δ) ε (j*j-1)-L|≤(j:ℝ)/8 :=
    endpoint_bound (j:=j) (by omega) hcpre
      (fun k hk => by rw [before_partial δ ε hj hk]) hpre
  have hbpost : |partialSum (pairSeries δ) ε (j*j+1)-L|≤(j:ℝ)/8 :=
    endpoint_bound (j:=j) (by omega) hcpost
      (fun k hk => by rw [after_partial δ ε hj hk]) hpost
  have ha := abs_le.mp hbpre
  have hb := abs_le.mp hbpost
  have hδj := abs_le.mp (hδ j)
  have hI : Finset.Ioc (j*j-1) (j*j+1) = {j*j,j*j+1} := by
    ext k
    simp only [Finset.mem_Ioc,Finset.mem_insert,Finset.mem_singleton]
    omega
  have hnot : j*j∉({j*j+1}:Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  have hnet := partial_sub (a:=pairSeries δ) (ε:=ε)
    (u:=j*j-1) (v:=j*j+1) (by omega)
  rw [hI,Finset.sum_insert hnot,Finset.sum_singleton,pairSeries_at_first δ hj,
    pairSeries_at_second δ hj] at hnet
  rcases hε (j*j) (by omega) with hs | hs <;>
    rcases hε (j*j+1) (by omega) with ht | ht
  · exfalso
    norm_num [hs,ht] at hnet
    linarith only [hnet,ha.1,ha.2,hb.1,hb.2,hδj.1,hδj.2,hjr]
  · norm_num [hs,ht]
  · norm_num [hs,ht]
  · exfalso
    norm_num [hs,ht] at hnet
    linarith only [hnet,ha.1,ha.2,hb.1,hb.2,hδj.1,hδj.2,hjr]

end ErdosHanani1962
