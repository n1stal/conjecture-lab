module
public import EH1962P1Endpoint

@[expose] public section
noncomputable section
namespace ErdosHanani1962.P1Param
open Filter Finset
open scoped BigOperators Classical Topology

/-- The partial-sum index at the end of startup (i=0), or group i. -/
def digitCut (p : P1Param) (j i : ℕ) : ℕ :=
  if i=0 then p.center j+1 else p.groupEnd j i

/-- Number of filler steps strictly before group i's endpoint. -/
def digitFill (p : P1Param) (j i : ℕ) : ℝ :=
  ∑ r ∈ Finset.Ico 0 i, (p.gap j r : ℝ)

def groupDigit (p : P1Param) (ε : ℕ → ℝ) (j i : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc (p.groupStart j i) (p.groupEnd j i), ε n

theorem digitCut_zero (p : P1Param) (j : ℕ) :
    p.digitCut j 0 = p.center j+1 := by simp [digitCut]

theorem digitCut_pos (p : P1Param) (j : ℕ) {i : ℕ} (hi : 0 < i) :
    p.digitCut j i = p.groupEnd j i := by simp [digitCut,ne_of_gt hi]

theorem digitCut_mono (p : P1Param) (j : ℕ) : Monotone (p.digitCut j) := by
  intro i k hik
  by_cases hi : i=0
  · subst i
    by_cases hk : k=0
    · subst k; rfl
    · rw [p.digitCut_zero,p.digitCut_pos j (Nat.pos_of_ne_zero hk)]
      have hs := p.groupStart_ge_center_add_two j k
      have he := p.groupStart_le_end j k
      omega
  · have hk : 0<k := by omega
    rw [p.digitCut_pos j (Nat.pos_of_ne_zero hi),p.digitCut_pos j hk]
    exact p.groupEnd_le hik

theorem digitCut_clusterEnd (p : P1Param) {j : ℕ} (hj : 1≤j) :
    p.digitCut j (6*j)=p.clusterEnd j := by
  rw [p.digitCut_pos j (by omega),clusterEnd]

theorem digitCut_gap_start (p : P1Param) (j i : ℕ) :
    p.digitCut j i + p.gap j i + 1 = p.groupStart j (i+1) := by
  by_cases hi : i=0
  · subst i
    rw [p.digitCut_zero,p.groupStart_first]
    simp [gap]
  · rw [p.digitCut_pos j (Nat.pos_of_ne_zero hi)]
    exact p.groupEnd_gap_add_one (by omega)

theorem digitCut_gap_le_next (p : P1Param) (j i : ℕ) :
    p.digitCut j i+p.gap j i ≤ p.digitCut j (i+1) := by
  rw [p.digitCut_pos j (i:=i+1) (by omega)]
  have h := p.digitCut_gap_start j i
  have h' := p.groupStart_le_end j (i+1)
  omega

theorem digitFill_zero (p : P1Param) (j : ℕ) : p.digitFill j 0=0 := by simp [digitFill]

theorem digitFill_succ (p : P1Param) (j i : ℕ) :
    p.digitFill j (i+1)=p.digitFill j i+(p.gap j i:ℝ) := by
  unfold digitFill
  rw [Finset.sum_Ico_succ_top (Nat.zero_le i)]

private theorem gap_zero (p : P1Param) (j : ℕ) : p.gap j 0=0 := by simp [gap]

theorem digitFill_le_total (p : P1Param) (j i : ℕ) :
    p.digitFill j i ≤ (p.fillerCount j:ℝ) := by
  unfold digitFill
  by_cases hi : i=0
  · subst i
    simp
  · have hI : Finset.Ico 0 i = insert 0 (Finset.Icc 1 (i-1)) := by
      ext k
      simp only [Finset.mem_Ico,Finset.mem_insert,Finset.mem_Icc]
      omega
    have h0 : 0∉Finset.Icc 1 (i-1) := by simp
    rw [hI,Finset.sum_insert h0,p.gap_zero,Nat.cast_zero,zero_add]
    exact_mod_cast p.gap_sum_le_fillerCount j (i-1)

theorem gap_le_total (p : P1Param) (j i : ℕ) :
    (p.gap j i:ℝ) ≤ (p.fillerCount j:ℝ) := by
  by_cases hi : 1 ≤ i ∧ i≤j
  · have hm : i ∈ Finset.Icc 1 j := Finset.mem_Icc.mpr hi
    unfold fillerCount
    exact_mod_cast (Finset.single_le_sum (f:=fun r : ℕ => p.gap j r)
      (fun _ _ => Nat.zero_le _) hm)
  · simp [gap,hi]

/-- Exact additivity for sums over successive half-open intervals. -/
theorem digit_sum_split (f : ℕ→ℝ) {u v w : ℕ} (huv:u≤v) (hvw:v≤w) :
    (∑ n ∈ Finset.Ioc u w,f n)=
      (∑ n ∈ Finset.Ioc u v,f n)+(∑ n ∈ Finset.Ioc v w,f n) := by
  have hI : Finset.Ioc u v ∪ Finset.Ioc v w = Finset.Ioc u w := by
    ext n
    simp only [Finset.mem_union,Finset.mem_Ioc]
    omega
  have hd : Disjoint (Finset.Ioc u v) (Finset.Ioc v w) := by
    apply Finset.disjoint_left.mpr
    intro n h1 h2
    simp only [Finset.mem_Ioc] at h1 h2
    omega
  rw [←hI,Finset.sum_union hd]

theorem digit_gap_unit (p : P1Param) {j : ℕ} (hj : 1≤j) {i n : ℕ}
    (hlo : p.digitCut j i<n) (hhi : n≤p.digitCut j i+p.gap j i) :
    p.seq n=1 := by
  by_cases hi : i=0
  · subst i
    rw [p.gap_zero,Nat.add_zero] at hhi
    omega
  · by_cases hij : i≤j
    · rw [p.digitCut_pos j (Nat.pos_of_ne_zero hi)] at hlo hhi
      exact p.seq_gap hj (by omega) hij hlo hhi
    · rw [p.gap_eq_zero (by omega),Nat.add_zero] at hhi
      omega

theorem digit_gap_abs (p : P1Param) {ε : ℕ→ℝ} (hs : Signed ε) {j : ℕ} (hj:1≤j)
    {i n : ℕ} (hlo:p.digitCut j i≤n) (hhi:n≤p.digitCut j i+p.gap j i) :
    |partialSum p.seq ε n-partialSum p.seq ε (p.digitCut j i)|≤(p.gap j i:ℝ) := by
  have hb := p.unit_partial_bound hs hlo
    (fun k hk1 hk2 => p.digit_gap_unit hj hk1 (hk2.trans hhi))
  exact hb.trans (by exact_mod_cast (show n-p.digitCut j i≤p.gap j i by omega))

theorem digit_group_interval (p : P1Param) (j i : ℕ) :
    Finset.Ioc (p.digitCut j i+p.gap j i) (p.digitCut j (i+1)) =
        Finset.Icc (p.groupStart j (i+1)) (p.groupEnd j (i+1)) := by
  rw [p.digitCut_pos j (i:=i+1) (by omega)]
  have h := p.digitCut_gap_start j i
  ext n
  simp only [Finset.mem_Ioc,Finset.mem_Icc]
  omega

theorem group_card (p : P1Param) (j i : ℕ) :
    (Finset.Icc (p.groupStart j i) (p.groupEnd j i)).card=p.mult := by
  rw [Nat.card_Icc,groupEnd]
  have hm := p.mult_pos
  omega

theorem group_unsigned_mass (p : P1Param) {j i : ℕ} (hj:1≤j) (hi:1 ≤ i) (hij:i≤6*j) :
    (∑ n ∈ Finset.Icc (p.groupStart j i) (p.groupEnd j i),p.seq n)=
      (p.mult:ℝ)*(p.scale j i:ℝ) := by
  have he : (∑ n ∈ Finset.Icc (p.groupStart j i) (p.groupEnd j i),p.seq n)=
      ∑ n ∈ Finset.Icc (p.groupStart j i) (p.groupEnd j i),(p.scale j i:ℝ) := by
    apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
    exact p.seq_group ⟨hj,hi,hij,hl,hu⟩
  rw [he,Finset.sum_const,p.group_card,nsmul_eq_mul]

theorem digit_group_step (p : P1Param) {ε : ℕ→ℝ} {j i : ℕ}
    (hj:1≤j) (hij:i+1≤6*j) :
    partialSum p.seq ε (p.digitCut j (i+1)) -
      partialSum p.seq ε (p.digitCut j i+p.gap j i)=
        p.groupDigit ε j (i+1)*(p.scale j (i+1):ℝ) := by
  rw [partial_sub (p.digitCut_gap_le_next j i),p.digit_group_interval]
  unfold groupDigit
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
  rw [p.seq_group ⟨hj,by omega,hij,hl,hu⟩]

theorem digit_group_partial_bound (p : P1Param) {ε : ℕ→ℝ} (hs : Signed ε)
    {j i n : ℕ} (hj:1≤j) (hij:i+1≤6*j)
    (hlo:p.digitCut j i+p.gap j i≤n) (hhi:n≤p.digitCut j (i+1)) :
    |partialSum p.seq ε n-partialSum p.seq ε (p.digitCut j i+p.gap j i)| ≤
      (p.mult:ℝ)*(p.scale j (i+1):ℝ) := by
  calc
    _ ≤ ∑ k ∈ Finset.Ioc (p.digitCut j i+p.gap j i) n,p.seq k :=
      p.partial_abs_le_sum hs hlo
    _ ≤ ∑ k ∈ Finset.Ioc (p.digitCut j i+p.gap j i) (p.digitCut j (i+1)),p.seq k :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
        have hh := Finset.mem_Ioc.mp hk
        exact Finset.mem_Ioc.mpr ⟨hh.1,hh.2.trans hhi⟩)
        (fun k _ _ => le_trans (by norm_num) (p.seq_ge_one k))
    _ = _ := by rw [p.digit_group_interval,p.group_unsigned_mass hj (by omega) hij]

private theorem digit_gap_unsigned_mass (p : P1Param) {j : ℕ} (hj:1≤j) (i:ℕ) :
    (∑ n ∈ Finset.Ioc (p.digitCut j i) (p.digitCut j i+p.gap j i),p.seq n) =
      (p.gap j i:ℝ) := by
  have he : (∑ n ∈ Finset.Ioc (p.digitCut j i) (p.digitCut j i+p.gap j i),p.seq n) =
      ∑ n ∈ Finset.Ioc (p.digitCut j i) (p.digitCut j i+p.gap j i),(1:ℝ) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hh := Finset.mem_Ioc.mp hn
    exact p.digit_gap_unit hj hh.1 hh.2
  rw [he,Finset.sum_const,Nat.card_Ioc,nsmul_eq_mul,mul_one]
  simp

private theorem digit_unsigned_step (p : P1Param) {j i : ℕ} (hj:1≤j) (hij:i+1≤6*j) :
    (∑ n ∈ Finset.Ioc (p.digitCut j i) (p.digitCut j (i+1)),p.seq n) =
      (p.gap j i:ℝ)+(p.mult:ℝ)*(p.scale j (i+1):ℝ) := by
  rw [digit_sum_split p.seq (Nat.le_add_right _ _) (p.digitCut_gap_le_next j i),
    p.digit_gap_unsigned_mass hj,p.digit_group_interval,p.group_unsigned_mass hj (by omega) hij]

/-- Literal unsigned mass between any two group cut indices. -/
theorem digit_unsigned_between (p : P1Param) {j i k : ℕ} (hj:1≤j) (hik:i≤k)
    (hk:k≤6*j) :
    (∑ n ∈ Finset.Ioc (p.digitCut j i) (p.digitCut j k),p.seq n) =
      (p.mult:ℝ)*(∑ r ∈ Finset.Ioc i k,(p.scale j r:ℝ))+
        (∑ r ∈ Finset.Ico i k,(p.gap j r:ℝ)) := by
  revert hk
  induction k, hik using Nat.le_induction with
  | base => intro hk; simp
  | succ k hik ih =>
      intro hk
      rw [digit_sum_split p.seq (p.digitCut_mono j hik)
          (p.digitCut_mono j (Nat.le_succ k)),ih (by omega),
        p.digit_unsigned_step hj hk,Finset.sum_Ioc_succ_top hik,Finset.sum_Ico_succ_top hik]
      ring

theorem digit_tail_gap_bound (p : P1Param) (j i : ℕ) :
    (∑ r ∈ Finset.Ico i (6*j),(p.gap j r:ℝ)) ≤ (p.fillerCount j:ℝ) := by
  apply le_trans _ (p.digitFill_le_total j (6*j))
  unfold digitFill
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun r hr => Finset.mem_Ico.mpr ⟨Nat.zero_le _,(Finset.mem_Ico.mp hr).2⟩)
    (fun _ _ _ => Nat.cast_nonneg _)

private theorem signed_sum_int_parity (ε : ℕ→ℝ) (F : Finset ℕ)
    (hs : ∀ n∈F, ε n=-1 ∨ ε n=1) :
    ∃ z : ℤ, (z:ℝ)=∑ n ∈ F,ε n ∧ z%2=(F.card:ℤ)%2 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert n F hn ih =>
      obtain ⟨z,hz,hpar⟩ := ih (fun k hk => hs k (Finset.mem_insert_of_mem hk))
      have hs' := hs n (Finset.mem_insert_self n F)
      rw [Finset.sum_insert hn,Finset.card_insert_of_notMem hn]
      rcases hs' with h|h
      · refine ⟨z-1,?_,?_⟩
        · rw [Int.cast_sub,Int.cast_one,hz,h]
          ring
        · push_cast
          omega
      · refine ⟨z+1,?_,?_⟩
        · rw [Int.cast_add,Int.cast_one,hz,h]
          ring
        · push_cast
          omega

/-- The net integer digit of the odd group is an odd integer. -/
theorem group_digit_odd (p : P1Param) {ε : ℕ→ℝ} (hs:Signed ε) (j i : ℕ) :
    ∃ z : ℤ, (z:ℝ)=p.groupDigit ε j i ∧ z%2=1 := by
  let F := Finset.Icc (p.groupStart j i) (p.groupEnd j i)
  obtain ⟨z,hz,hpar⟩ := signed_sum_int_parity ε F (fun n hn => hs n (by
    have hlo := (Finset.mem_Icc.mp hn).1
    have hstart := p.groupStart_ge_center_add_two j i
    omega))
  refine ⟨z,hz,?_⟩
  have hc : F.card=p.mult := p.group_card j i
  rw [hc] at hpar
  obtain ⟨t,ht⟩ := p.mult_odd
  have ht' : (p.mult:ℤ)=2*(t:ℤ)+1 := by exact_mod_cast (show p.mult=2*t+1 by omega)
  rw [ht'] at hpar
  omega

/-- Exact startup change from the two consecutive startup terms. -/
theorem startup_step (p : P1Param) {ε : ℕ→ℝ} {j : ℕ} (hj:1≤j) :
    partialSum p.seq ε (p.digitCut j 0)-partialSum p.seq ε (p.center j-1)=
      (ε (p.center j)*(1+p.lam)+ε (p.center j+1))*(p.scale j 0:ℝ) := by
  rw [p.digitCut_zero,partial_sub (by omega : p.center j-1≤p.center j+1)]
  have hc := p.center_pos hj
  have hI : Finset.Ioc (p.center j-1) (p.center j+1) =
      {p.center j,p.center j+1} := by
    ext n
    simp only [Finset.mem_Ioc,Finset.mem_insert,Finset.mem_singleton]
    omega
  rw [hI,Finset.sum_insert (by simp),Finset.sum_singleton,p.seq_start hj,p.seq_second hj]
  ring

end ErdosHanani1962.P1Param
