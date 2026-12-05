module
public import EH1962P1Geometric
public import EH1962P1Sequence

@[expose] public section
noncomputable section
namespace ErdosHanani1962.P1Param
open Filter Finset
open scoped BigOperators Classical Topology

def spanBound (p : P1Param) (j i l : ℕ) : ℕ :=
  2+p.mult*(l+1)+l*p.D^(3*j+i+l)

def spanBudget (p : P1Param) (l : ℕ) : ℕ :=
  2+p.mult*(l+1)+l*p.D^l

private theorem gap_le_span_pow (p : P1Param) {j i l r : ℕ}
    (hi : 1 ≤ i) (hr : r≤l) :
    p.gap j (i+r) ≤ p.D^(3*j+i+l) := by
  by_cases h : i+r≤j
  · rw [p.gap_eq_pow (by omega) h]
    exact Nat.pow_le_pow_right p.D_pos (by omega)
  · rw [p.gap_eq_zero (by omega)]
    exact Nat.zero_le _

private theorem groupStart_span (p : P1Param) {j i l : ℕ} (hi : 1 ≤ i) :
    ∀ r≤l, p.groupStart j (i+r) ≤
      p.groupStart j i+r*(p.mult+p.D^(3*j+i+l)) := by
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hr
    have hprev := ih (by omega)
    have hg := p.gap_le_span_pow (j:=j) (i:=i) (l:=l) (r:=r) hi (by omega)
    rw [show i+(r+1)=i+r+1 by omega,p.groupStart_succ (by omega)]
    calc
      _ ≤ p.groupStart j i+r*(p.mult+p.D^(3*j+i+l))+p.mult+p.D^(3*j+i+l) := by omega
      _ = _ := by ring

theorem groupEnd_span (p : P1Param) {j i l n : ℕ} (hi : 1 ≤ i)
    (hn : p.groupStart j i≤n) :
    p.groupEnd j (i+l) ≤ n+p.spanBound j i l := by
  have hs := p.groupStart_span (j:=j) (l:=l) hi l le_rfl
  have he : p.groupEnd j (i+l) ≤ p.groupStart j (i+l)+p.mult := by
    unfold groupEnd
    omega
  have hb : l*(p.mult+p.D^(3*j+i+l))+p.mult+2=p.spanBound j i l := by
    unfold spanBound
    ring
  omega

theorem startupEnd_span (p : P1Param) {j l n : ℕ} (hl : 1≤l)
    (hn : p.center j≤n) :
    p.groupEnd j l ≤ n+p.spanBound j 0 l := by
  have hs := p.groupStart_span (j:=j) (i:=1) (l:=l-1) (by omega) (l-1) le_rfl
  rw [show 1+(l-1)=l by omega,p.groupStart_first] at hs
  have hp : 3*j+1+(l-1)=3*j+0+l := by omega
  rw [hp] at hs
  have he : p.groupEnd j l≤p.groupStart j l+p.mult := by unfold groupEnd; omega
  have hmul := Nat.mul_le_mul_right (p.mult+p.D^(3*j+0+l))
    (show l-1≤l by omega)
  have hb : l*(p.mult+p.D^(3*j+0+l))+p.mult+2=p.spanBound j 0 l := by
    unfold spanBound
    ring
  omega

/-- The exact span budget times the current group's scale is bounded by
a fixed multiple of the center power; no logarithmic estimates. -/
theorem span_mul_scale_le (p : P1Param) {j i l : ℕ} (hi : i≤6*j) :
    p.spanBound j i l*p.scale j i ≤ p.spanBudget l*p.D^(12*j) := by
  have hs : p.scale j i≤p.D^(12*j) :=
    (p.scale_le_max j i).trans (Nat.pow_le_pow_right p.D_pos (by omega))
  have hp : p.D^(3*j+i+l)*p.scale j i=p.D^l*p.D^(12*j) := by
    unfold scale
    rw [← pow_add,← pow_add]
    congr 1
    omega
  unfold spanBound spanBudget
  calc
    _ = (2+p.mult*(l+1))*p.scale j i+l*(p.D^(3*j+i+l)*p.scale j i) := by ring
    _ ≤ (2+p.mult*(l+1))*p.D^(12*j)+l*(p.D^l*p.D^(12*j)) := by
      rw [hp]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hs) _
    _ = _ := by ring

theorem span_fits (p : P1Param) {η : ℝ} (hη : 0<η) {j i l n : ℕ}
    (hi : i≤6*j) (hn : p.center j≤n)
    (ha : p.seq n≤2*(p.scale j i:ℝ))
    (hbudget : 2*(p.spanBudget l:ℝ)≤η*(j:ℝ)) :
    p.spanBound j i l≤⌊η*(n:ℝ)/p.seq n⌋₊ := by
  have hpos : 0<p.seq n := lt_of_lt_of_le zero_lt_one (p.seq_ge_one n)
  apply Nat.le_floor
  apply (le_div_iff₀ hpos).2
  have hs : (p.spanBound j i l:ℝ)*(p.scale j i:ℝ)≤
      (p.spanBudget l:ℝ)*(p.D:ℝ)^(12*j) := by
    exact_mod_cast p.span_mul_scale_le (l:=l) hi
  calc
    _ ≤ (p.spanBound j i l:ℝ)*(2*(p.scale j i:ℝ)) :=
      mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)
    _ = 2*((p.spanBound j i l:ℝ)*(p.scale j i:ℝ)) := by ring
    _ ≤ 2*((p.spanBudget l:ℝ)*(p.D:ℝ)^(12*j)) :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = (2*(p.spanBudget l:ℝ))*(p.D:ℝ)^(12*j) := by ring
    _ ≤ (η*(j:ℝ))*(p.D:ℝ)^(12*j) :=
      mul_le_mul_of_nonneg_right hbudget (by positivity)
    _ = η*(p.center j:ℝ) := by unfold center; push_cast; ring
    _ ≤ η*(n:ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hη.le

def groupTimes (p : P1Param) (j : ℕ) (I : Finset ℕ) : Finset ℕ :=
  I.biUnion (fun r=>Finset.Icc (p.groupStart j r) (p.groupEnd j r))

theorem groupTimes_mass (p : P1Param) {j : ℕ} (hj : 1≤j) (I : Finset ℕ)
    (hI : ∀ i∈I,1 ≤ i ∧ i≤6*j) :
    (∑ n ∈ p.groupTimes j I,p.seq n) =
      (p.mult:ℝ)*(∑ i ∈ I,(p.scale j i:ℝ)) := by
  have hd : Set.PairwiseDisjoint (↑I : Set ℕ)
      (fun i => Finset.Icc (p.groupStart j i) (p.groupEnd j i)) := by
    intro i hi k hk hne
    apply Finset.disjoint_left.mpr
    intro n hn hn'
    obtain ⟨hlo,hup⟩ := Finset.mem_Icc.mp hn
    obtain ⟨hlo',hup'⟩ := Finset.mem_Icc.mp hn'
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · have hh := p.groupEnd_lt_groupStart (j:=j) (hI i hi).1 hlt
      omega
    · have hh := p.groupEnd_lt_groupStart (j:=j) (hI k hk).1 hlt
      omega
  unfold groupTimes
  rw [Finset.sum_biUnion hd,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := hI i hi
  have hc : (Finset.Icc (p.groupStart j i) (p.groupEnd j i)).card=p.mult := by
    rw [Nat.card_Icc,groupEnd]
    have hm := p.mult_pos
    omega
  calc
    _ = ∑ _n ∈ Finset.Icc (p.groupStart j i) (p.groupEnd j i),
        (p.scale j i:ℝ) := by
      apply Finset.sum_congr rfl
      intro n hn
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
      exact p.seq_group ⟨hj,hi'.1,hi'.2,hl,hu⟩
    _ = _ := by rw [Finset.sum_const,hc,nsmul_eq_mul]

theorem futureTimes_subset (p : P1Param) {η : ℝ} {j i l n : ℕ}
    (hn : n<p.groupStart j (i+1))
    (he : p.groupEnd j (i+l)≤n+⌊η*(n:ℝ)/p.seq n⌋₊) :
    p.groupTimes j (Finset.Ioc i (i+l)) ⊆
      Finset.Icc (n+1) (n+⌊η*(n:ℝ)/p.seq n⌋₊) := by
  intro t ht
  unfold groupTimes at ht
  obtain ⟨r,hr,ht'⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨hrlo,hrhi⟩ := Finset.mem_Ioc.mp hr
  obtain ⟨htlo,hthi⟩ := Finset.mem_Icc.mp ht'
  have hlo := p.groupStart_le (j:=j) (show i+1≤r by omega)
  have hhi := p.groupEnd_le (j:=j) hrhi
  exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩

theorem future_mass_lower (p : P1Param) {η : ℝ} {j i l n : ℕ}
    (hj : 1≤j) (hil : i+l≤6*j)
    (hn : n<p.groupStart j (i+1))
    (he : p.groupEnd j (i+l)≤n+⌊η*(n:ℝ)/p.seq n⌋₊) :
    p.forwardFactor l*(p.scale j i:ℝ) ≤ forwardWindow p.seq n η := by
  have hs := p.futureTimes_subset (η:=η) hn he
  have hm := p.groupTimes_mass hj (Finset.Ioc i (i+l)) (by
    intro r hr
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hr
    exact ⟨Nat.succ_le_of_lt ((Nat.zero_le i).trans_lt hl),hu.trans hil⟩)
  rw [p.next_mass_exact hil] at hm
  rw [← hm]
  unfold forwardWindow
  exact Finset.sum_le_sum_of_subset_of_nonneg hs
    (by intro t ht hn; linarith [p.seq_ge_one t])

theorem startup_mass_lower (p : P1Param) {η : ℝ} {j l : ℕ}
    (hj : 1≤j) (hl : 1≤l) (hjl : l≤6*j)
    (hfit : p.spanBound j 0 l≤⌊η*(p.center j:ℝ)/p.seq (p.center j)⌋₊) :
    (1+p.forwardFactor l)*(p.scale j 0:ℝ) ≤ forwardWindow p.seq (p.center j) η := by
  let n:=p.center j
  let I:=Finset.Ioc 0 l
  have he : p.groupEnd j (0+l)≤n+⌊η*(n:ℝ)/p.seq n⌋₊ := by
    have hh := p.startupEnd_span (j:=j) (n:=n) hl le_rfl
    dsimp [n] at hfit ⊢
    simpa only [zero_add] using hh.trans (Nat.add_le_add_left hfit _)
  have hn : n<p.groupStart j (0+1) := by rw [zero_add,p.groupStart_first]; dsimp [n]; omega
  have hs : p.groupTimes j I⊆Finset.Icc (n+1) (n+⌊η*(n:ℝ)/p.seq n⌋₊) :=
    by simpa only [I,zero_add] using p.futureTimes_subset (i:=0) (l:=l) hn he
  have hspan : 1≤p.spanBound j 0 l := by unfold spanBound; omega
  have hfit' : p.spanBound j 0 l≤⌊η*(n:ℝ)/p.seq n⌋₊ := hfit
  have hmem : n+1∈Finset.Icc (n+1) (n+⌊η*(n:ℝ)/p.seq n⌋₊) :=
    Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  have hnmem : n+1∉p.groupTimes j I := by
    intro hm
    unfold groupTimes at hm
    obtain ⟨r,hr,hmr⟩ := Finset.mem_biUnion.mp hm
    have hh := p.groupStart_ge_center_add_two j r
    have hmr' := (Finset.mem_Icc.mp hmr).1
    dsimp [n] at hmr'
    omega
  have hsub : insert (n+1) (p.groupTimes j I)⊆
      Finset.Icc (n+1) (n+⌊η*(n:ℝ)/p.seq n⌋₊) := by
    intro t ht
    rcases Finset.mem_insert.mp ht with ht|ht
    · rw [ht]; exact hmem
    · exact hs ht
  have hm := p.groupTimes_mass hj I (by
    intro r hr
    have h := Finset.mem_Ioc.mp hr
    exact ⟨Nat.succ_le_of_lt h.1,h.2.trans hjl⟩)
  have hm' : (p.mult:ℝ)*(∑ r ∈ I,(p.scale j r:ℝ)) =
      p.forwardFactor l*(p.scale j 0:ℝ) := by
    simpa only [zero_add,I] using p.next_mass_exact (i:=0) (l:=l) (by omega : 0+l≤6*j)
  have hv : (∑ t ∈ insert (n+1) (p.groupTimes j I),p.seq t) =
      (1+p.forwardFactor l)*(p.scale j 0:ℝ) := by
    rw [Finset.sum_insert hnmem,hm,hm']
    dsimp [n]
    rw [p.seq_second hj]
    ring
  rw [← hv]
  unfold forwardWindow
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub
    (by intro t ht hnot; linarith [p.seq_ge_one t])

end ErdosHanani1962.P1Param
