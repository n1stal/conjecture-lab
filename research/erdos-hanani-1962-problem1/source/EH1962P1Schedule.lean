module
public import EH1962P1Parameters

@[expose] public section
noncomputable section
namespace ErdosHanani1962.P1Param
open Filter Finset
open scoped BigOperators Classical Topology

theorem scale_pos (p : P1Param) (j i : ℕ) : 0 < p.scale j i := by
  unfold scale
  exact Nat.pow_pos p.D_pos

theorem pad_pos (p : P1Param) (j : ℕ) : 0 < p.pad j := by
  unfold pad
  exact Nat.pow_pos p.D_pos

theorem scale_le_max (p : P1Param) (j i : ℕ) : p.scale j i ≤ p.D^(9*j) := by
  unfold scale
  exact Nat.pow_le_pow_right p.D_pos (Nat.sub_le _ _)

theorem scale_focus_ge (p : P1Param) {j i : ℕ} (hi : i ≤ j) :
    p.D^(8*j) ≤ p.scale j i := by
  unfold scale
  exact Nat.pow_le_pow_right p.D_pos (by omega)

theorem scale_prev (p : P1Param) {j i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 9*j) :
    p.scale j (i-1) = p.D*p.scale j i := by
  unfold scale
  rw [show 9*j-(i-1)=9*j-i+1 by omega, pow_succ, mul_comm]

theorem gap_eq_pow (p : P1Param) {j i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ j) :
    p.gap j i = p.D^(3*j+i) := ite_eq_left ⟨hi,hi'⟩

theorem gap_eq_zero (p : P1Param) {j i : ℕ} (hi : j < i) :
    p.gap j i = 0 := by unfold gap; exact ite_eq_right (by omega)

theorem gap_mul_scale (p : P1Param) {j i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ j) :
    p.gap j i*p.scale j i = p.D^(12*j) := by
  rw [p.gap_eq_pow hi hi',scale,← pow_add]
  congr 1
  omega

theorem fillerCount_le (p : P1Param) (j : ℕ) : p.fillerCount j ≤ j*p.D^(4*j) := by
  have hc : (Finset.Icc 1 j).card = j := by rw [Nat.card_Icc]; omega
  unfold fillerCount
  calc
    _ ≤ ∑ i ∈ Finset.Icc 1 j, p.D^(4*j) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨h1,hj⟩ := Finset.mem_Icc.mp hi
      rw [p.gap_eq_pow h1 hj]
      exact Nat.pow_le_pow_right p.D_pos (by omega)
    _ = _ := by simp [Finset.sum_const,hc]

theorem gap_sum_le_fillerCount (p : P1Param) (j i : ℕ) :
    (∑ r ∈ Finset.Icc 1 i, p.gap j r) ≤ p.fillerCount j := by
  by_cases hi : i ≤ j
  · unfold fillerCount
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun r hr => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1,
        (Finset.mem_Icc.mp hr).2.trans hi⟩) (by intros; exact Nat.zero_le _)
  · unfold fillerCount
    apply le_of_eq
    symm
    apply Finset.sum_subset
    · intro r hr
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1,(Finset.mem_Icc.mp hr).2.trans (by omega : j ≤ i)⟩
    · intro r hr hn
      have hr1 := (Finset.mem_Icc.mp hr).1
      have hrj : j < r := by
        by_contra h
        exact hn (Finset.mem_Icc.mpr ⟨hr1,by omega⟩)
      exact p.gap_eq_zero hrj

theorem gap_sum_eq_fillerCount (p : P1Param) {j i : ℕ} (hji : j ≤ i) :
    (∑ r ∈ Finset.Icc 1 i,p.gap j r) = p.fillerCount j := by
  unfold fillerCount
  symm
  apply Finset.sum_subset
  · intro r hr
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1,(Finset.mem_Icc.mp hr).2.trans hji⟩
  · intro r hr hn
    have hr1 := (Finset.mem_Icc.mp hr).1
    have hrj : j < r := by
      by_contra h
      exact hn (Finset.mem_Icc.mpr ⟨hr1,by omega⟩)
    exact p.gap_eq_zero hrj

theorem groupStart_first (p : P1Param) (j : ℕ) :
    p.groupStart j 1 = p.center j+2 := by
  simp [groupStart]

theorem groupStart_ge_center_add_two (p : P1Param) (j i : ℕ) :
    p.center j+2 ≤ p.groupStart j i := by
  unfold groupStart
  omega

theorem groupStart_succ (p : P1Param) {j i : ℕ} (hi : 1 ≤ i) :
    p.groupStart j (i+1) = p.groupStart j i+p.mult+p.gap j i := by
  have hI : Finset.Icc 1 i = insert i (Finset.Icc 1 (i-1)) := by
    ext k
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega
  have hn : i ∉ Finset.Icc 1 (i-1) := by
    simp only [Finset.mem_Icc]
    omega
  have hm : p.mult*i = p.mult*(i-1)+p.mult := by
    conv_lhs => rw [show i=(i-1)+1 by omega]
    rw [Nat.mul_add,Nat.mul_one]
  unfold groupStart
  simp only [Nat.add_sub_cancel]
  rw [hI,Finset.sum_insert hn,hm]
  omega

theorem groupStart_le (p : P1Param) {j i k : ℕ} (hik : i ≤ k) :
    p.groupStart j i ≤ p.groupStart j k := by
  unfold groupStart
  have hm := Nat.mul_le_mul_left p.mult (Nat.sub_le_sub_right hik 1)
  have hs : (∑ r ∈ Finset.Icc 1 (i-1),p.gap j r) ≤
      ∑ r ∈ Finset.Icc 1 (k-1),p.gap j r :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun r hr => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1,
        (Finset.mem_Icc.mp hr).2.trans (Nat.sub_le_sub_right hik 1)⟩)
      (by intros; exact Nat.zero_le _)
  omega

theorem groupEnd_le (p : P1Param) {j i k : ℕ} (hik : i ≤ k) :
    p.groupEnd j i ≤ p.groupEnd j k := by
  unfold groupEnd
  have := p.groupStart_le (j:=j) hik
  omega

theorem groupStart_le_end (p : P1Param) (j i : ℕ) :
    p.groupStart j i ≤ p.groupEnd j i := by
  unfold groupEnd
  have := p.mult_pos
  omega

theorem groupEnd_gap_add_one (p : P1Param) {j i : ℕ} (hi : 1 ≤ i) :
    p.groupEnd j i+p.gap j i+1 = p.groupStart j (i+1) := by
  rw [p.groupStart_succ hi,groupEnd]
  have := p.mult_pos
  omega

theorem groupEnd_lt_groupStart (p : P1Param) {j i k : ℕ} (hi : 1 ≤ i)
    (hik : i < k) : p.groupEnd j i < p.groupStart j k := by
  have hh := p.groupEnd_gap_add_one (j:=j) hi
  have hm := p.groupStart_le (j:=j) (show i+1≤k by omega)
  omega

theorem center_ge_index (p : P1Param) (j : ℕ) : j ≤ p.center j := by
  unfold center
  have h : 1 ≤ p.D^(12*j) := Nat.pow_pos p.D_pos
  simpa using Nat.mul_le_mul_left j h

theorem center_pos (p : P1Param) {j : ℕ} (hj : 1 ≤ j) : 0 < p.center j :=
  lt_of_lt_of_le (show 0<j by omega) (p.center_ge_index j)

theorem center_ge_twice_index (p : P1Param) {j : ℕ} (hj : 1 ≤ j) :
    2*j ≤ p.center j := by
  unfold center
  have hp : p.D ≤ p.D^(12*j) := by
    simpa only [pow_one] using (Nat.pow_le_pow_right p.D_pos (show 1≤12*j by omega))
  have hd := p.D_ge
  have hh := Nat.mul_le_mul_left j (show 2≤p.D^(12*j) by omega)
  simpa only [mul_comm 2 j] using hh

theorem twice_pad_le_center (p : P1Param) {j : ℕ} (hj : 1 ≤ j) :
    2*p.pad j ≤ p.center j := by
  have hp : p.D≤p.D^(5*j) := by
    simpa only [pow_one] using (Nat.pow_le_pow_right p.D_pos (show 1≤5*j by omega))
  have hd := p.D_ge
  unfold pad center
  rw [show 12*j=7*j+5*j by omega,pow_add]
  calc
    _ ≤ p.D^(7*j)*p.D^(5*j) := by
      rw [mul_comm 2]
      exact Nat.mul_le_mul_left _ (show 2≤p.D^(5*j) by omega)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (p.D^(7*j)*p.D^(5*j)) hj

theorem center_sub_pad_ge_index (p : P1Param) {j : ℕ} (hj : 1 ≤ j) :
    j ≤ p.center j-p.pad j := by
  have := p.center_ge_twice_index hj
  have := p.twice_pad_le_center hj
  omega

theorem center_succ (p : P1Param) (j : ℕ) :
    p.center (j+1) = (j+1)*p.D^(12*j)*p.D^12 := by
  unfold center
  rw [show 12*(j+1)=12*j+12 by omega,pow_add,mul_assoc]

theorem center_mul_four_lt_succ (p : P1Param) (j : ℕ) :
    4*p.center j < p.center (j+1) := by
  have hd := p.D_ge
  have hp : p.D≤p.D^12 := by
    simpa only [pow_one] using (Nat.pow_le_pow_right p.D_pos (show 1≤12 by decide))
  have hm : 4*j < (j+1)*p.D^12 := by
    have hh := Nat.mul_le_mul_left (j+1) (show 4≤p.D^12 by omega)
    omega
  rw [p.center_succ,center]
  calc
    4*(j*p.D^(12*j)) = (4*j)*p.D^(12*j) := by ring
    _ < ((j+1)*p.D^12)*p.D^(12*j) := Nat.mul_lt_mul_of_pos_right hm (Nat.pow_pos p.D_pos)
    _ = _ := by ring

theorem center_strictMono (p : P1Param) : StrictMono p.center := by
  apply strictMono_nat_of_lt_succ
  intro j
  have := p.center_mul_four_lt_succ j
  omega

theorem center_mul_four_lt (p : P1Param) {j k : ℕ} (hjk : j < k) :
    4*p.center j < p.center k :=
  (p.center_mul_four_lt_succ j).trans_le (p.center_strictMono.monotone (by omega))

theorem clusterEnd_eq (p : P1Param) {j : ℕ} (hj : 1 ≤ j) :
    p.clusterEnd j+1 = p.center j+2+6*j*p.mult+p.fillerCount j := by
  unfold clusterEnd groupEnd groupStart
  rw [p.gap_sum_eq_fillerCount (show j≤6*j-1 by omega)]
  have hm : p.mult*(6*j-1)+p.mult = 6*j*p.mult := by
    calc
      _ = p.mult*((6*j-1)+1) := by ring
      _ = _ := by rw [show 6*j-1+1=6*j by omega,mul_comm]
  have hp := p.mult_pos
  omega

theorem clusterEnd_ge_center (p : P1Param) (j : ℕ) : p.center j ≤ p.clusterEnd j := by
  unfold clusterEnd
  have h0 := p.groupStart_ge_center_add_two j (6*j)
  have h1 := p.groupStart_le_end j (6*j)
  omega

theorem clusterEnd_add_one_le (p : P1Param) {j : ℕ} (hj : 1 ≤ j) :
    p.clusterEnd j+1 ≤ p.center j+2*j*p.D^(4*j) := by
  rw [p.clusterEnd_eq hj]
  have hf := p.fillerCount_le j
  have hd := p.D_ge
  have hm := p.mult_le
  have hpow : p.D^3 ≤ p.D^(4*j) :=
    Nat.pow_le_pow_right p.D_pos (by omega)
  have h1 : 7*p.D ≤ p.D^2 := by
    simpa only [pow_two,mul_comm 7] using (Nat.mul_le_mul_left p.D hd)
  have h2 : 49*p.D ≤ p.D^3 := by
    calc
      _ ≤ 7*(p.D^2) := by
        have hh := Nat.mul_le_mul_left 7 h1
        simpa only [← mul_assoc, show (7:ℕ)*7=49 by decide] using hh
      _ ≤ _ := by
        rw [pow_succ, mul_comm 7]
        exact Nat.mul_le_mul_left _ hd
  have hb : 2+6*p.mult ≤ p.D^(4*j) := by omega
  have hmul := Nat.mul_le_mul_left j hb
  have hlin : 2+6*j*p.mult ≤ j*p.D^(4*j) := by
    have hrew : j*(2+6*p.mult) = 2*j+6*j*p.mult := by ring
    rw [hrew] at hmul
    omega
  rw [show 2*j*p.D^(4*j)=2*(j*p.D^(4*j)) by ring]
  omega

theorem twice_cluster_length_le_center (p : P1Param) {j : ℕ} (hj : 1 ≤ j) :
    2*(p.clusterEnd j+1-p.center j) ≤ p.center j := by
  have hh := p.clusterEnd_add_one_le hj
  have hp : p.D≤p.D^(8*j) := by
    simpa only [pow_one] using (Nat.pow_le_pow_right p.D_pos (show 1≤8*j by omega))
  have hd := p.D_ge
  have hmul := Nat.mul_le_mul_left (j*p.D^(4*j)) (show 4≤p.D^(8*j) by omega)
  have hre : p.center j = (j*p.D^(4*j))*p.D^(8*j) := by
    unfold center
    rw [show 12*j=4*j+8*j by omega,pow_add,mul_assoc]
  rw [← hre] at hmul
  have hre' : (j*p.D^(4*j))*4=2*(2*j*p.D^(4*j)) := by ring
  rw [hre'] at hmul
  omega

theorem clusterEnd_add_pad_le_two_center (p : P1Param) {j : ℕ} (hj : 1 ≤ j) :
    p.clusterEnd j+p.pad j ≤ 2*p.center j := by
  have := p.twice_cluster_length_le_center hj
  have := p.twice_pad_le_center hj
  have := p.clusterEnd_ge_center j
  omega

theorem padded_disjoint (p : P1Param) {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) :
    p.clusterEnd j+p.pad j < p.center k-p.pad k := by
  have h1 := p.clusterEnd_add_pad_le_two_center hj
  have h2 := p.center_mul_four_lt hjk
  have h3 := p.twice_pad_le_center (show 1≤k by omega)
  omega

theorem focusEnd_le_clusterEnd (p : P1Param) {j : ℕ} (hj : 1 ≤ j) :
    p.focusEnd j ≤ p.clusterEnd j := by
  unfold focusEnd clusterEnd
  have h0 := p.groupEnd_gap_add_one (j:=j) hj
  have h1 := p.groupStart_le (j:=j) (show j+1≤6*j by omega)
  have h2 := p.groupStart_le_end j (6*j)
  omega

def ClusterAt (p : P1Param) (j n : ℕ) : Prop :=
  1 ≤ j ∧ p.center j ≤ n ∧ n ≤ p.clusterEnd j

def GroupAt (p : P1Param) (j i n : ℕ) : Prop :=
  1 ≤ j ∧ 1 ≤ i ∧ i ≤ 6*j ∧ p.groupStart j i ≤ n ∧ n ≤ p.groupEnd j i

theorem groupAt_cluster (p : P1Param) {j i n : ℕ} (hg : p.GroupAt j i n) :
    p.ClusterAt j n := by
  obtain ⟨hj,hi,hij,hlo,hhi⟩ := hg
  have h0 := p.groupStart_ge_center_add_two j i
  have h1 := p.groupEnd_le (j:=j) hij
  exact ⟨hj,by omega,hhi.trans h1⟩

theorem cluster_start (p : P1Param) {j : ℕ} (hj : 1 ≤ j) :
    p.ClusterAt j (p.center j) :=
  ⟨hj,le_rfl,p.clusterEnd_ge_center j⟩

theorem cluster_second (p : P1Param) {j : ℕ} (hj : 1 ≤ j) :
    p.ClusterAt j (p.center j+1) := by
  have h0 := p.groupStart_ge_center_add_two j (6*j)
  have h1 := p.groupStart_le_end j (6*j)
  exact ⟨hj,by omega,by unfold clusterEnd; omega⟩

theorem clusterAt_unique (p : P1Param) {j k n : ℕ}
    (hj : p.ClusterAt j n) (hk : p.ClusterAt k n) : j = k := by
  obtain ⟨hj1,hjl,hju⟩ := hj
  obtain ⟨hk1,hkl,hku⟩ := hk
  rcases lt_trichotomy j k with h|h|h
  · have := p.padded_disjoint hj1 h
    omega
  · exact h
  · have := p.padded_disjoint hk1 h
    omega

theorem GroupAt_unique (p : P1Param) {j i k l n : ℕ}
    (hj : p.GroupAt j i n) (hk : p.GroupAt k l n) : j=k ∧ i=l := by
  have h := p.clusterAt_unique (p.groupAt_cluster hj) (p.groupAt_cluster hk)
  subst k
  obtain ⟨hj1,hi,hi6,hil,hiu⟩ := hj
  obtain ⟨_,hl,hl6,hll,hlu⟩ := hk
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy i l with h|h|h
  · have := p.groupEnd_lt_groupStart (j:=j) hi h
    omega
  · exact h
  · have := p.groupEnd_lt_groupStart (j:=j) hl h
    omega

theorem padded_only_cluster (p : P1Param) {j k n : ℕ} (hj : 1 ≤ j)
    (hlo : p.center j-p.pad j≤n) (hhi : n≤p.clusterEnd j+p.pad j)
    (hk : p.ClusterAt k n) : k=j := by
  obtain ⟨hk1,hkl,hku⟩ := hk
  rcases lt_trichotomy k j with h|h|h
  · have := p.padded_disjoint hk1 h
    omega
  · exact h
  · have := p.padded_disjoint hj h
    omega

end ErdosHanani1962.P1Param

