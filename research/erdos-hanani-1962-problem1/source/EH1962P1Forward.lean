module
public import EH1962P1ForwardWindows

@[expose] public section
noncomputable section
namespace ErdosHanani1962.P1Param
open Filter Finset
open scoped BigOperators Classical Topology

private theorem scale_ge_index (p : P1Param) {j i : ℕ} (hi : i≤6*j) :
    j≤p.scale j i := by
  unfold scale
  exact (Nat.lt_pow_self p.D_one_lt).le.trans
    (Nat.pow_le_pow_right p.D_pos (by omega))

private theorem tail_scale_sq_le (p : P1Param) {j i l : ℕ}
    (hl : l≤j) (hi : i≤6*j) (ht : 6*j < i+l) :
    p.scale j i^2≤p.D^(12*j) := by
  unfold scale
  rw [← pow_mul]
  exact Nat.pow_le_pow_right p.D_pos (by omega)

/-- A forward window always contains at least as much mass as its
integer length because all terms of the constructed sequence are ≥1. -/
theorem forwardWindow_ge_length (p : P1Param) (n : ℕ) (η : ℝ) :
    (⌊η*(n:ℝ)/p.seq n⌋₊:ℝ)≤forwardWindow p.seq n η := by
  let h := ⌊η*(n:ℝ)/p.seq n⌋₊
  have hc : (Finset.Icc (n+1) (n+h)).card=h := by rw [Nat.card_Icc]; omega
  change (h:ℝ)≤∑ k ∈ Finset.Icc (n+1) (n+h),p.seq k
  calc
    _ = ∑ _k ∈ Finset.Icc (n+1) (n+h),(1:ℝ) := by rw [Finset.sum_const,hc,nsmul_eq_mul,mul_one]
    _ ≤ _ := Finset.sum_le_sum (fun k _ => p.seq_ge_one k)

private theorem forward_of_small_square (p : P1Param) {C η : ℝ} (hη : 0<η)
    {n : ℕ} (hsmall : (|C|+η+2)*(p.seq n)^2≤η*(n:ℝ)) :
    C*p.seq n+η<forwardWindow p.seq n η := by
  have h1 := p.seq_ge_one n
  have hp : 0<p.seq n := by linarith
  have hd : (|C|+η+2)*p.seq n≤η*(n:ℝ)/p.seq n := by
    apply (le_div_iff₀ hp).2
    calc
      _ = (|C|+η+2)*(p.seq n)^2 := by ring
      _ ≤ _ := hsmall
  have hc : C*p.seq n ≤ |C| * p.seq n :=
    mul_le_mul_of_nonneg_right (le_abs_self C) hp.le
  have he : η≤η*p.seq n := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 hη.le
  have htwo : 2≤2*p.seq n := by linarith
  have hsum : C*p.seq n+η+1≤(|C|+η+2)*p.seq n := by nlinarith
  have hf := Nat.lt_floor_add_one (η*(n:ℝ)/p.seq n)
  have hm := p.forwardWindow_ge_length n η
  linarith

private theorem large_cluster_of_large_time (p : P1Param) {J j n : ℕ}
    (hn : 2*p.center J+1≤n) (hc : p.ClusterAt j n) : J≤j := by
  by_contra! h
  have hj := hc.1
  have hN := hc.2.2
  have hh := p.clusterEnd_add_pad_le_two_center hj
  have hlt := p.center_strictMono h
  omega

/-- At any fixed tolerance, all sufficiently late cluster scales obey
the simultaneous span, strict mass-gap and final-tail budgets. -/
private theorem forward_cluster_budgets (p : P1Param) {C η : ℝ} (hη : 0<η)
    {l : ℕ} (hA : C<p.forwardFactor l)
    (hS : C*(1+p.lam)<1+p.forwardFactor l) :
    ∃ J : ℕ, 1≤J ∧ l≤J ∧ ∀ j≥J,
      2*(p.spanBudget l:ℝ)≤η*(j:ℝ) ∧
      η<(p.forwardFactor l-C)*(j:ℝ) ∧
      η<(1+p.forwardFactor l-C*(1+p.lam))*(j:ℝ) ∧
      |C|+η+2≤η*(j:ℝ) := by
  obtain ⟨J₁,hJ₁⟩ := exists_nat_gt (2*(p.spanBudget l:ℝ)/η)
  obtain ⟨J₂,hJ₂⟩ := exists_nat_gt (η/(p.forwardFactor l-C))
  obtain ⟨J₃,hJ₃⟩ := exists_nat_gt (η/(1+p.forwardFactor l-C*(1+p.lam)))
  obtain ⟨J₄,hJ₄⟩ := exists_nat_gt ((|C|+η+2)/η)
  let J:=max 1 (max l (max J₁ (max J₂ (max J₃ J₄))))
  refine ⟨J,by dsimp [J]; omega,by dsimp [J]; omega,?_⟩
  intro j hj
  have h₁ : (J₁:ℝ)≤j := by exact_mod_cast (show J₁≤j by dsimp [J] at hj; omega)
  have h₂ : (J₂:ℝ)≤j := by exact_mod_cast (show J₂≤j by dsimp [J] at hj; omega)
  have h₃ : (J₃:ℝ)≤j := by exact_mod_cast (show J₃≤j by dsimp [J] at hj; omega)
  have h₄ : (J₄:ℝ)≤j := by exact_mod_cast (show J₄≤j by dsimp [J] at hj; omega)
  have hb₁ := (div_lt_iff₀ hη).mp (hJ₁.trans_le h₁)
  have hb₂ := (div_lt_iff₀ (sub_pos.mpr hA)).mp (hJ₂.trans_le h₂)
  have hb₃ := (div_lt_iff₀ (sub_pos.mpr hS)).mp (hJ₃.trans_le h₃)
  have hb₄ := (div_lt_iff₀ hη).mp (hJ₄.trans_le h₄)
  exact ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩

/-- Literal eventually-everywhere forward mass condition for every
constant below this grouped geometric construction's c0. -/
theorem seq_forward (p : P1Param) {C : ℝ} (hC : C<p.c0) :
    ForwardMass C p.seq := by
  intro η hη
  obtain ⟨l,hl,hA,hS⟩ := p.exists_forwardFactor hC
  obtain ⟨J,hJ1,hJl,hbud⟩ := p.forward_cluster_budgets hη hA hS
  obtain ⟨N,hN⟩ := exists_nat_gt ((|C|+η+2)/η)
  filter_upwards [eventually_ge_atTop (max (2*p.center J+1) N)] with n hn
  have hn0 : 2*p.center J+1≤n := (le_max_left _ _).trans hn
  have hnN : N≤n := (le_max_right _ _).trans hn
  refine ⟨by omega,fun _ => ?_⟩
  by_cases hstart : ∃ j,1≤j ∧ n=p.center j
  · obtain ⟨j,hj,he⟩ := hstart
    have hc : p.ClusterAt j n := by rw [he]; exact p.cluster_start hj
    have hJj := p.large_cluster_of_large_time hn0 hc
    obtain ⟨hspan,hgap,hsgap,htail⟩ := hbud j hJj
    have hl6 : l≤6*j := by omega
    have hval : p.seq n=(1+p.lam)*(p.scale j 0:ℝ) := by rw [he,p.seq_start hj]
    have hval2 : p.seq n≤2*(p.scale j 0:ℝ) := by
      rw [hval]
      exact mul_le_mul_of_nonneg_right (by linarith [p.lam_le_quarter]) (Nat.cast_nonneg _)
    have hfit := p.span_fits hη (j:=j) (i:=0) (l:=l) (n:=n)
      (by omega) hc.2.1 hval2 hspan
    rw [he] at hfit
    have hm := p.startup_mass_lower (η:=η) hj hl hl6 hfit
    have hjB : (j:ℝ)≤(p.scale j 0:ℝ) := by exact_mod_cast p.scale_ge_index (i:=0) (by omega : 0≤6*j)
    have hstrict : η<(1+p.forwardFactor l-C*(1+p.lam))*(p.scale j 0:ℝ) :=
      hsgap.trans_le (mul_le_mul_of_nonneg_left hjB (sub_nonneg.mpr hS.le))
    rw [he,p.seq_start hj]
    nlinarith only [hm,hstrict]
  · by_cases hsecond : ∃ j,1≤j ∧ n=p.center j+1
    · obtain ⟨j,hj,he⟩ := hsecond
      have hc : p.ClusterAt j n := by rw [he]; exact p.cluster_second hj
      have hJj := p.large_cluster_of_large_time hn0 hc
      obtain ⟨hspan,hgap,hsgap,htail⟩ := hbud j hJj
      have hl6 : l≤6*j := by omega
      have hval : p.seq n=(p.scale j 0:ℝ) := by rw [he,p.seq_second hj]
      have hval2 : p.seq n≤2*(p.scale j 0:ℝ) := by
        rw [hval]
        linarith [show (0:ℝ)≤(p.scale j 0:ℝ) by positivity]
      have hfit := p.span_fits hη (j:=j) (i:=0) (l:=l) (n:=n)
        (by omega) hc.2.1 hval2 hspan
      have hst : p.groupEnd j l≤n+p.spanBound j 0 l := p.startupEnd_span hl hc.2.1
      have hend : p.groupEnd j (0+l)≤n+⌊η*(n:ℝ)/p.seq n⌋₊ := by
        rw [zero_add]
        exact hst.trans (Nat.add_le_add_left hfit n)
      have hfuture : n<p.groupStart j (0+1) := by
        rw [zero_add,p.groupStart_first,he]
        omega
      have hm := p.future_mass_lower (η:=η) (j:=j) (i:=0) (l:=l)
        hj (by omega) hfuture hend
      have hjB : (j:ℝ)≤(p.scale j 0:ℝ) := by exact_mod_cast p.scale_ge_index (i:=0) (by omega : 0≤6*j)
      have hstrict : η<(p.forwardFactor l-C)*(p.scale j 0:ℝ) :=
        hgap.trans_le (mul_le_mul_of_nonneg_left hjB (sub_nonneg.mpr hA.le))
      rw [hval]
      nlinarith only [hm,hstrict]
    · by_cases hgroup : ∃ j i, p.GroupAt j i n
      · obtain ⟨j,i,hg⟩ := hgroup
        have hc := p.groupAt_cluster hg
        have hJj := p.large_cluster_of_large_time hn0 hc
        obtain ⟨hspan,hgap,hsgap,htail⟩ := hbud j hJj
        obtain ⟨hj,hi,hij,hlo,hup⟩ := hg
        have hval : p.seq n=(p.scale j i:ℝ) := p.seq_group ⟨hj,hi,hij,hlo,hup⟩
        by_cases heil : i+l≤6*j
        · have hval2 : p.seq n≤2*(p.scale j i:ℝ) := by
            rw [hval]
            linarith [show (0:ℝ)≤(p.scale j i:ℝ) by positivity]
          have hfit := p.span_fits hη hij hc.2.1 hval2 hspan
          have hst := p.groupEnd_span (l:=l) hi hlo
          have hend : p.groupEnd j (i+l)≤n+⌊η*(n:ℝ)/p.seq n⌋₊ := by omega
          have hfuture : n<p.groupStart j (i+1) :=
            hup.trans_lt (p.groupEnd_lt_groupStart hi (by omega))
          have hm := p.future_mass_lower hj heil hfuture hend
          have hjB : (j:ℝ)≤(p.scale j i:ℝ) := by exact_mod_cast p.scale_ge_index hij
          have hstrict : η<(p.forwardFactor l-C)*(p.scale j i:ℝ) :=
            hgap.trans_le (mul_le_mul_of_nonneg_left hjB (sub_nonneg.mpr hA.le))
          rw [hval]
          nlinarith only [hm,hstrict]
        · apply p.forward_of_small_square hη
          have hsq : (p.scale j i:ℝ)^2≤(p.D:ℝ)^(12*j) := by
            exact_mod_cast p.tail_scale_sq_le (by omega : l≤j) hij (by omega)
          have hK : 0≤|C|+η+2 := by positivity
          rw [hval]
          calc
            _ ≤ (|C|+η+2)*(p.D:ℝ)^(12*j) := mul_le_mul_of_nonneg_left hsq hK
            _ ≤ (η*(j:ℝ))*(p.D:ℝ)^(12*j) :=
              mul_le_mul_of_nonneg_right htail (by positivity)
            _ = η*(p.center j:ℝ) := by unfold center; push_cast; ring
            _ ≤ η*(n:ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hc.2.1) hη.le
      · have hval : p.seq n=1 := p.seq_eq_one_of_not_spike
          (fun j hj he => hstart ⟨j,hj,he⟩)
          (fun j hj he => hsecond ⟨j,hj,he⟩)
          (fun j i hg => hgroup ⟨j,i,hg⟩)
        apply p.forward_of_small_square hη
        rw [hval,one_pow,mul_one]
        have hh := (div_lt_iff₀ hη).mp (hN.trans_le (show (N:ℝ)≤n by exact_mod_cast hnN))
        linarith

end ErdosHanani1962.P1Param
