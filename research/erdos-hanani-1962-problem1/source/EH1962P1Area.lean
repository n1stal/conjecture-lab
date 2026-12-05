module
public import EH1962P1Digit

@[expose] public section
noncomputable section
namespace ErdosHanani1962.P1Param
open Filter Finset
open scoped BigOperators Classical Topology

private theorem signed_lower_of_abs {σ x B : ℝ} (hσ : σ=-1 ∨ σ=1)
    (h : |x|≤B) : -B≤σ*x := by
  obtain ⟨hl,hr⟩ := abs_le.mp h
  rcases hσ with hσ|hσ <;> rw [hσ] <;> linarith

private theorem signed_le_abs {σ x : ℝ} (hσ : σ=-1 ∨ σ=1) :
    σ*x≤|x| := by
  rcases hσ with hσ|hσ
  · rw [hσ,neg_one_mul]
    exact neg_le_abs _
  · rw [hσ,one_mul]
    exact le_abs_self _

private theorem focus_gap_point_lower (p : P1Param) {ε : ℕ→ℝ} (hs : Signed ε)
    {L σ : ℝ} (hσ:σ=-1 ∨ σ=1) {j i n : ℕ} (hj:1≤j)
    (_hi:i≤j)
    (hbefore:|partialSum p.seq ε (p.center j-1)-L|<2*(p.pad j:ℝ))
    (hres:|partialSum p.seq ε (p.digitCut j i)-L-σ*p.lam*(p.scale j i:ℝ)|≤
      |partialSum p.seq ε (p.center j-1)-L|+p.digitFill j i)
    (hmargin:4*(p.pad j:ℝ)+(p.fillerCount j:ℝ)<(p.lam/4)*(p.scale j i:ℝ))
    (hlo:p.digitCut j i≤n) (hhi:n≤p.digitCut j i+p.gap j i) :
    (p.lam/2)*(p.scale j i:ℝ) ≤ σ*(partialSum p.seq ε n-L) := by
  have hgap := p.digit_gap_abs hs hj hlo hhi
  have hfill := p.digitFill_le_total j i
  have hF := p.gap_le_total j i
  have hP : 0≤(p.pad j:ℝ) := by positivity
  have hterr :
      |partialSum p.seq ε n-L-σ*p.lam*(p.scale j i:ℝ)|<
        (p.lam/2)*(p.scale j i:ℝ) := by
    calc
      _ = |(partialSum p.seq ε n-partialSum p.seq ε (p.digitCut j i))+
          (partialSum p.seq ε (p.digitCut j i)-L-σ*p.lam*(p.scale j i:ℝ))| := by
        congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ < _ := by nlinarith
  have hh := abs_lt.mp hterr
  rcases hσ with hσ|hσ
  · rw [hσ] at hh ⊢
    nlinarith [hh.2]
  · rw [hσ] at hh ⊢
    nlinarith [hh.1]

private theorem focus_gap_sum_lower (p : P1Param) {ε : ℕ→ℝ} (hs : Signed ε)
    {L σ : ℝ} (hσ:σ=-1 ∨ σ=1) {j i : ℕ} (hj:1≤j) (hi:i≤j)
    (hbefore:|partialSum p.seq ε (p.center j-1)-L|<2*(p.pad j:ℝ))
    (hres:|partialSum p.seq ε (p.digitCut j i)-L-σ*p.lam*(p.scale j i:ℝ)|≤
      |partialSum p.seq ε (p.center j-1)-L|+p.digitFill j i)
    (hmargin:4*(p.pad j:ℝ)+(p.fillerCount j:ℝ)<(p.lam/4)*(p.scale j i:ℝ)) :
    (p.lam/2)*((p.gap j i:ℝ)*(p.scale j i:ℝ)) ≤
      ∑ n ∈ Finset.Ioc (p.digitCut j i) (p.digitCut j i+p.gap j i),
        σ*(partialSum p.seq ε n-L) := by
  have hc : (Finset.Ioc (p.digitCut j i) (p.digitCut j i+p.gap j i)).card=p.gap j i := by
    rw [Nat.card_Ioc]
    omega
  calc
    _ = ∑ n ∈ Finset.Ioc (p.digitCut j i) (p.digitCut j i+p.gap j i),
          (p.lam/2)*(p.scale j i:ℝ) := by
      rw [Finset.sum_const,hc,nsmul_eq_mul]
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hn
      exact p.focus_gap_point_lower hs hσ hj hi hbefore hres hmargin hl.le hu

/-- Uniform within-group bound using the previous ideal residual and
only the unsigned mass of the present group. -/
private theorem focus_group_point_bound (p : P1Param) {ε : ℕ→ℝ} (hs : Signed ε)
    {L σ : ℝ} (hσ:σ=-1 ∨ σ=1) {j i n : ℕ} (hj:1≤j) (hi:i+1≤j)
    (hbefore:|partialSum p.seq ε (p.center j-1)-L|<2*(p.pad j:ℝ))
    (hres:|partialSum p.seq ε (p.digitCut j i)-L-σ*p.lam*(p.scale j i:ℝ)|≤
      |partialSum p.seq ε (p.center j-1)-L|+p.digitFill j i)
    (hlo:p.digitCut j i+p.gap j i≤n) (hhi:n≤p.digitCut j (i+1)) :
    |partialSum p.seq ε n-L|≤((p.mult:ℝ)+6)*(p.D:ℝ)^(9*j) := by
  let B : ℝ := (p.D:ℝ)^(9*j)
  have hB : 0≤B := by dsimp [B]; positivity
  have hpad : (p.pad j:ℝ)≤B := by dsimp [B]; exact_mod_cast p.pad_le_scale_max j
  have hF : (p.fillerCount j:ℝ)≤(p.pad j:ℝ) := by exact_mod_cast p.fillerCount_le_pad j
  have hfill := p.digitFill_le_total j i
  have hgapTotal := p.gap_le_total j i
  have hgap := p.digit_gap_abs hs hj (i:=i)
    (n:=p.digitCut j i+p.gap j i) (Nat.le_add_right _ _) le_rfl
  have hgroup := p.digit_group_partial_bound hs hj (i:=i) (by omega) hlo hhi
  have hscale : (p.scale j i:ℝ)≤B := by dsimp [B]; exact_mod_cast p.scale_le_max j i
  have hscale' : (p.scale j (i+1):ℝ)≤B := by dsimp [B]; exact_mod_cast p.scale_le_max j (i+1)
  have hlam := p.lam_pos
  have hlamsmall := p.lam_le_quarter
  have hσabs : |σ|=1 := by rcases hσ with h|h <;> rw [h] <;> norm_num
  have hideal : |σ*p.lam*(p.scale j i:ℝ)|≤B := by
    rw [abs_mul,abs_mul,hσabs,one_mul,abs_of_pos hlam,abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      _ ≤ p.lam*B := mul_le_mul_of_nonneg_left hscale hlam.le
      _ ≤ 1*B := mul_le_mul_of_nonneg_right (by linarith) hB
      _ = B := one_mul _
  have htri := abs_sub_le (partialSum p.seq ε (p.digitCut j i)-L)
    (σ*p.lam*(p.scale j i:ℝ)) 0
  simp only [sub_zero] at htri
  have hcut : |partialSum p.seq ε (p.digitCut j i)-L|≤
      |partialSum p.seq ε (p.center j-1)-L|+p.digitFill j i+B := by
    linarith
  have hgroupMass : (p.mult:ℝ)*(p.scale j (i+1):ℝ)≤(p.mult:ℝ)*B :=
    mul_le_mul_of_nonneg_left hscale' (Nat.cast_nonneg _)
  have hpre := abs_sub_le (partialSum p.seq ε (p.digitCut j i+p.gap j i))
    (partialSum p.seq ε (p.digitCut j i)) L
  have hfin := abs_sub_le (partialSum p.seq ε n)
    (partialSum p.seq ε (p.digitCut j i+p.gap j i)) L
  change |partialSum p.seq ε n-L|≤((p.mult:ℝ)+6)*B
  nlinarith

private theorem focus_group_sum_lower (p : P1Param) {ε : ℕ→ℝ} (hs : Signed ε)
    {L σ : ℝ} (hσ:σ=-1 ∨ σ=1) {j i : ℕ} (hj:1≤j) (hi:i+1≤j)
    (hbefore:|partialSum p.seq ε (p.center j-1)-L|<2*(p.pad j:ℝ))
    (hres:|partialSum p.seq ε (p.digitCut j i)-L-σ*p.lam*(p.scale j i:ℝ)|≤
      |partialSum p.seq ε (p.center j-1)-L|+p.digitFill j i) :
    -(p.mult:ℝ)*((p.mult:ℝ)+6)*(p.D:ℝ)^(9*j) ≤
      ∑ n∈Finset.Ioc (p.digitCut j i+p.gap j i) (p.digitCut j (i+1)),
        σ*(partialSum p.seq ε n-L) := by
  rw [p.digit_group_interval]
  calc
    _ = ∑ n∈Finset.Icc (p.groupStart j (i+1)) (p.groupEnd j (i+1)),
        -(((p.mult:ℝ)+6)*(p.D:ℝ)^(9*j)) := by
      rw [Finset.sum_const,p.group_card,nsmul_eq_mul]
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro n hn
      have hmem : n ∈ Finset.Ioc (p.digitCut j i+p.gap j i) (p.digitCut j (i+1)) := by
        rw [p.digit_group_interval]
        exact hn
      obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hmem
      exact signed_lower_of_abs hσ (p.focus_group_point_bound hs hσ hj hi hbefore hres hl.le hu)

private theorem startup_unsigned_mass (p : P1Param) {j : ℕ} (hj:1≤j) :
    (∑ n∈Finset.Ioc (p.center j-1) (p.center j+1),p.seq n)=
        (2+p.lam)*(p.scale j 0:ℝ) := by
  have hc := p.center_pos hj
  have hI : Finset.Ioc (p.center j-1) (p.center j+1) =
      {p.center j,p.center j+1} := by
    ext n
    simp only [Finset.mem_Ioc,Finset.mem_insert,Finset.mem_singleton]
    omega
  rw [hI,Finset.sum_insert (by simp),Finset.sum_singleton,p.seq_start hj,p.seq_second hj]
  ring

private theorem startup_point_bound (p : P1Param) {ε : ℕ→ℝ} (hs:Signed ε) {L:ℝ}
    {j n : ℕ} (hj:1≤j)
    (hbefore:|partialSum p.seq ε (p.center j-1)-L|<2*(p.pad j:ℝ))
    (hlo:p.center j-1≤n) (hhi:n≤p.center j+1) :
    |partialSum p.seq ε n-L| ≤ ((p.mult:ℝ)+6)*(p.D:ℝ)^(9*j) := by
  let B : ℝ := (p.D:ℝ)^(9*j)
  have hB : 0≤B := by dsimp [B]; positivity
  have hpad : (p.pad j:ℝ)≤B := by dsimp [B]; exact_mod_cast p.pad_le_scale_max j
  have hscale : (p.scale j 0:ℝ)≤B := by dsimp [B]; exact_mod_cast p.scale_le_max j 0
  have hlam := p.lam_pos
  have hlamsmall := p.lam_le_quarter
  have hmass := p.startup_unsigned_mass hj
  have hpart := p.partial_abs_le_sum hs hlo
  have hmono :
      (∑ k∈Finset.Ioc (p.center j-1) n,p.seq k)≤
        ∑ k∈Finset.Ioc (p.center j-1) (p.center j+1),p.seq k :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => by
        obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hk
        exact Finset.mem_Ioc.mpr ⟨hl,hu.trans hhi⟩)
      (fun k _ _ => le_trans (by norm_num) (p.seq_ge_one k))
  have htri := abs_sub_le (partialSum p.seq ε n) (partialSum p.seq ε (p.center j-1)) L
  have hmassB : (2+p.lam)*(p.scale j 0:ℝ)≤3*B := calc
    _ ≤ (2+p.lam)*B := mul_le_mul_of_nonneg_left hscale (by linarith)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hB
  have hmult : 0≤(p.mult:ℝ) := by positivity
  rw [hmass] at hmono
  change |partialSum p.seq ε n-L|≤((p.mult:ℝ)+6)*B
  nlinarith

private theorem startup_sum_lower (p : P1Param) {ε : ℕ→ℝ} (hs:Signed ε) {L σ:ℝ}
    (hσ:σ=-1 ∨ σ=1) {j:ℕ}(hj:1≤j)
    (hbefore:|partialSum p.seq ε (p.center j-1)-L|<2*(p.pad j:ℝ)) :
    -2*((p.mult:ℝ)+6)*(p.D:ℝ)^(9*j) ≤
      ∑ n∈Finset.Ioc (p.center j-1) (p.digitCut j 0 + p.gap j 0),
        σ*(partialSum p.seq ε n-L) := by
  rw [p.digitCut_zero,show p.gap j 0=0 by simp [gap],Nat.add_zero]
  have hc := p.center_pos hj
  have hcard : (Finset.Ioc (p.center j-1) (p.center j+1)).card=2 := by
    rw [Nat.card_Ioc]
    omega
  calc
    _ = ∑ n ∈ Finset.Ioc (p.center j-1) (p.center j+1),
        -(((p.mult:ℝ)+6)*(p.D:ℝ)^(9*j)) := by
      rw [Finset.sum_const,hcard,nsmul_eq_mul]
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hn
      exact signed_lower_of_abs hσ (p.startup_point_bound hs hj hbefore hl.le hu)

/-- All focused gaps contribute the forced signed area; startup and
within-group steps are pessimistically charged their absolute cost. -/
private theorem focus_prefix_lower (p : P1Param) {ε : ℕ→ℝ} (hs:Signed ε) {L σ:ℝ}
    (hσ:σ=-1 ∨ σ=1) {j:ℕ}(hj:1≤j)
    (hbefore:|partialSum p.seq ε (p.center j-1)-L|<2*(p.pad j:ℝ))
    (hres:∀ i≤j,
      |partialSum p.seq ε (p.digitCut j i)-L-σ*p.lam*(p.scale j i:ℝ)|≤
        |partialSum p.seq ε (p.center j-1)-L|+p.digitFill j i)
    (hmargin:∀ i≤j,4*(p.pad j:ℝ)+(p.fillerCount j:ℝ) <
      (p.lam/4)*(p.scale j i:ℝ)) :
    ∀ i≤j,
      (p.lam/2)*(∑ r∈Finset.Icc 1 i,(p.gap j r:ℝ)*(p.scale j r:ℝ)) -
        (2+(i:ℝ)*(p.mult:ℝ))*((p.mult:ℝ)+6)*(p.D:ℝ)^(9*j) ≤
      ∑ n∈Finset.Ioc (p.center j-1) (p.digitCut j i+p.gap j i),
        σ*(partialSum p.seq ε n-L) := by
  intro i
  induction i with
  | zero =>
      intro hi
      have h := p.startup_sum_lower hs hσ hj hbefore
      simpa using h
  | succ i ih =>
      intro hi
      have hp := ih (by omega)
      have hg := p.focus_group_sum_lower hs hσ hj hi hbefore (hres i (by omega))
      have hgap := p.focus_gap_sum_lower hs hσ hj hi hbefore (hres (i+1) hi) (hmargin (i+1) hi)
      have hle : p.center j-1≤p.digitCut j i+p.gap j i := by
        have hh := p.digitCut_mono j (Nat.zero_le i)
        rw [p.digitCut_zero] at hh
        omega
      rw [digit_sum_split (fun n => σ*(partialSum p.seq ε n-L))
          (hle.trans (p.digitCut_gap_le_next j i)) (Nat.le_add_right _ _),
        digit_sum_split (fun n => σ*(partialSum p.seq ε n-L)) hle
          (p.digitCut_gap_le_next j i),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ i+1)]
      push_cast
      nlinarith only [hp,hg,hgap]

/-- No full choice of signs in the constructed positive divergent
sequence can have a finite literal Cesàro limit. -/
theorem seq_no_cesaro (p : P1Param) {ε : ℕ→ℝ} {L : ℝ}
    (hs:Signed ε) (hc:Tendsto (cesaro p.seq ε) atTop (𝓝 L)) : False := by
  have hlam := p.lam_pos
  obtain ⟨M,hM⟩ := cesaro_small_interval hc (δ:=p.lam/8) (by positivity)
  let K : ℝ := ((p.mult:ℝ)+2)*((p.mult:ℝ)+6)
  have hK : 0≤K := by dsimp [K]; positivity
  have hEv : ∀ᶠ j : ℕ in atTop,
      1≤j ∧ M+1≤j ∧
      |partialSum p.seq ε (p.center j-1)-L|<2*(p.pad j:ℝ) ∧
      |partialSum p.seq ε (p.clusterEnd j)-L|<2*(p.pad j:ℝ) ∧
      (∀ i≤j,4*(p.pad j:ℝ)+(p.fillerCount j:ℝ)<(p.lam/4)*(p.scale j i:ℝ)) ∧
      K*(j:ℝ)*(p.D:ℝ)^(9*j)≤(p.lam/4)*(p.center j:ℝ) := by
    filter_upwards [p.endpoint_eventual hs hc,p.eventually_margin (p.lam/4) (by positivity),
      p.eventually_group_cost_le K (p.lam/4) hK (by positivity),
      eventually_ge_atTop (M+1)] with j he hm hcost hj
    exact ⟨he.1,hj,he.2.1,he.2.2,hm.2,hcost⟩
  obtain ⟨j,hj,hMj,hbefore,hafter,hmargin,hcost⟩ := hEv.exists
  obtain ⟨σ,hσ,hres⟩ := p.focused_residual hs hj hbefore hafter hmargin
  have harea := p.focus_prefix_lower hs hσ hj hbefore hres hmargin j le_rfl
  rw [p.focused_gap_mass,p.digitCut_pos j (by omega)] at harea
  have hI : Finset.Ioc (p.center j-1) (p.groupEnd j j+p.gap j j) =
      Finset.Icc (p.center j) (p.focusEnd j) := by
    have hN := p.center_pos hj
    ext n
    simp only [focusEnd,Finset.mem_Ioc,Finset.mem_Icc]
    omega
  rw [hI,← Finset.mul_sum] at harea
  have hjr : 1≤(j:ℝ) := by exact_mod_cast hj
  have hB : 0≤(p.D:ℝ)^(9*j) := by positivity
  have hmul : 0≤(p.mult:ℝ)+6 := by positivity
  have hcost' :
      (2+(j:ℝ)*(p.mult:ℝ))*((p.mult:ℝ)+6)*(p.D:ℝ)^(9*j)≤
        K*(j:ℝ)*(p.D:ℝ)^(9*j) := by
    dsimp [K]
    have hh : 2+(j:ℝ)*(p.mult:ℝ)≤((p.mult:ℝ)+2)*(j:ℝ) := by nlinarith
    calc
      _ ≤ (((p.mult:ℝ)+2)*(j:ℝ))*((p.mult:ℝ)+6)*(p.D:ℝ)^(9*j) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hmul) hB
      _ = _ := by ring
  have hlarge :
      (p.lam/4)*(p.center j:ℝ)≤
        |∑ k∈Finset.Icc (p.center j) (p.focusEnd j),(partialSum p.seq ε k-L)| := by
    have hsign := signed_le_abs (x:=∑ k∈Finset.Icc (p.center j) (p.focusEnd j),
      (partialSum p.seq ε k-L)) hσ
    linarith
  have hN := p.center_ge_index j
  have hfocus : p.center j≤p.focusEnd j := by
    unfold focusEnd
    have h1 := p.groupStart_ge_center_add_two j j
    have h2 := p.groupStart_le_end j j
    omega
  have hfocus' : p.focusEnd j≤2*p.center j :=
    (p.focusEnd_le_clusterEnd hj).trans
      ((Nat.le_add_right _ _).trans (p.clusterEnd_add_pad_le_two_center hj))
  have hsmall := hM (p.center j) (p.focusEnd j) (p.center j)
    (by omega) (by omega) hfocus hfocus'
  have hnpos : 0<(p.center j:ℝ) := by exact_mod_cast p.center_pos hj
  nlinarith [mul_pos hlam hnpos]

end ErdosHanani1962.P1Param
