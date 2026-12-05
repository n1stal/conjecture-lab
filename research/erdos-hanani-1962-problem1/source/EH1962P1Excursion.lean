module
public import EH1962P1Steering

@[expose] public section
noncomputable section
namespace ErdosHanani1962
open Filter Finset
open scoped BigOperators Classical Topology

/-- Exact finite telescoping for actual consecutive-state increments. -/
theorem state_diff_sum_Ioc {f g : ℕ → ℝ} {u v : ℕ} (huv : u ≤ v)
    (h : ∀ n ∈ Finset.Ioc u v, f n-f (n-1)=g n) :
    f v-f u = ∑ n ∈ Finset.Ioc u v,g n := by
  induction v with
  | zero =>
    have hu : u=0 := by omega
    subst u
    simp
  | succ v ih =>
    by_cases hu : u ≤ v
    · have hp := ih hu (fun n hn => h n
        (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hn).1,
          (Finset.mem_Ioc.mp hn).2.trans (Nat.le_succ v)⟩))
      have hs := h (v+1) (Finset.mem_Ioc.mpr ⟨by omega,le_rfl⟩)
      rw [show v+1-1=v by omega] at hs
      rw [Finset.sum_Ioc_succ_top hu]
      linarith
    · have he : u=v+1 := by omega
      subst u
      simp

theorem unsigned_Ioc_diff (a : ℕ → ℝ) {M k : ℕ} (hMk : M ≤ k) :
    (∑ j ∈ Finset.Icc 1 k,a j)-(∑ j ∈ Finset.Icc 1 M,a j) =
      ∑ j ∈ Finset.Ioc M k,a j := by
  simpa [partialSum] using
    (partial_sub (a:=a) (ε:=fun _ => (1:ℝ)) hMk)

theorem nonpositive_state_step {a d : ℕ → ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → 0 ≤ a n)
    (hstep : ∀ n : ℕ, 1 ≤ n → 
      d n-d (n-1)=a n ∨ d n-d (n-1) = -a n)
    {n : ℕ} (hn : 1 ≤ n) (hdown : d n ≤ d (n-1)) :
    d n-d (n-1) = -a n := by
  rcases hstep n hn with he | he
  · linarith [ha n hn]
  · exact he

/-- Credited C=2 argument: any positive excursion has a last strict
upward step. The literal forward mass condition limits its ensuing area. -/
theorem upper_excursion {a δ d T : ℕ → ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → 0 ≤ a n)
    (hD : Divergent a)
    (hδ : ∀ n, 0 < δ n)
    (hδlim : Tendsto δ atTop (𝓝 0))
    (hF : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 
      (0 < a n → 2*a n+δ n < forwardWindow a n (δ n)))
    (hstep : ∀ n : ℕ, 1 ≤ n → 
      d n-d (n-1)=a n ∨ d n-d (n-1) = -a n)
    (hTstep : ∀ n : ℕ, 1 ≤ n → T n=T (n-1)+d n)
    (hP : ∀ n : ℕ, 1 ≤ n → d (n-1) < d n → 0 ≤ d n → 
      T (n-1) ≤ 0 ∧ 0 < a n ∧ d n < 2*a n+δ n)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, 0 ≤ d k → T k ≤ ε*(k:ℝ) := by
  obtain ⟨M₁,hM₁⟩ := eventually_atTop.1 hF
  obtain ⟨M₂,hM₂⟩ := Metric.tendsto_atTop.mp hδlim (ε/3) (by positivity)
  let M := max M₁ M₂
  have hMδ : ∀ m, M < m → 3*δ m ≤ ε := by
    intro m hm
    have hm₂ : M₂ ≤ m := (le_max_right _ _).trans hm.le
    have ht := hM₂ m hm₂
    rw [Real.dist_eq,sub_zero,abs_of_pos (hδ m)] at ht
    linarith
  have hMF : ∀ m, M < m → 0 < a m → 
      2*a m+δ m < forwardWindow a m (δ m) := by
    intro m hm ham
    exact (hM₁ m ((le_max_left _ _).trans hm.le)).2 ham
  have hpref : ∀ᶠ k : ℕ in atTop,
      (∑ j ∈ Finset.Icc 1 M,a j)+d M+1 ≤ ∑ j ∈ Finset.Icc 1 k,a j :=
    (tendsto_atTop.1 hD) _
  filter_upwards [eventually_ge_atTop (M+1),hpref] with k hk hsum
  intro hdk
  have hMk : M ≤ k := by omega
  have hmass : d M < ∑ j ∈ Finset.Ioc M k,a j := by
    linarith [unsigned_Ioc_diff a hMk]
  let S := (Finset.Ioc M k).filter (fun n => d (n-1) < d n)
  have hSne : S.Nonempty := by
    by_contra hn
    have hall : ∀ j ∈ Finset.Ioc M k, d j-d (j-1) = -a j := by
      intro j hj
      have hpos : 1 ≤ j := by have := (Finset.mem_Ioc.mp hj).1; omega
      apply nonpositive_state_step ha hstep hpos
      by_contra! h
      apply hn
      exact ⟨j,Finset.mem_filter.mpr ⟨hj,h⟩⟩
    have hdif := state_diff_sum_Ioc hMk hall
    rw [Finset.sum_neg_distrib] at hdif
    linarith
  let m := S.max' hSne
  have hmS : m ∈ S := Finset.max'_mem _ _
  have hm := Finset.mem_filter.mp hmS
  have hmM : M < m := (Finset.mem_Ioc.mp hm.1).1
  have hmk : m ≤ k := (Finset.mem_Ioc.mp hm.1).2
  have hm1 : 1 ≤ m := by omega
  have hup : d (m-1) < d m := hm.2
  have htail : ∀ j ∈ Finset.Ioc m k, d j-d (j-1) = -a j := by
    intro j hj
    have hml := (Finset.mem_Ioc.mp hj).1
    have hjk := (Finset.mem_Ioc.mp hj).2
    apply nonpositive_state_step ha hstep (by omega)
    by_contra! h
    have hmem : j ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨by omega,hjk⟩,h⟩
    have hjm : j ≤ m := Finset.le_max' _ _ hmem
    omega
  have hfall : ∀ u v : ℕ, m ≤ u → u ≤ v → v ≤ k → 
      d v-d u = -(∑ j ∈ Finset.Ioc u v,a j) := by
    intro u v hmu huv hvk
    have h := state_diff_sum_Ioc huv (g:=fun j=> -a j) (f:=d) (fun j hj =>
      htail j (Finset.mem_Ioc.mpr
        ⟨lt_of_le_of_lt hmu (Finset.mem_Ioc.mp hj).1,
          (Finset.mem_Ioc.mp hj).2.trans hvk⟩))
    simpa [Finset.sum_neg_distrib] using h
  have hdec : ∀ u v : ℕ, m ≤ u → u ≤ v → v ≤ k → d v ≤ d u := by
    intro u v hmu huv hvk
    have hs := hfall u v hmu huv hvk
    have hn : 0 ≤ ∑ j ∈ Finset.Ioc u v,a j := by
      apply Finset.sum_nonneg
      intro j hj
      apply ha
      have := (Finset.mem_Ioc.mp hj).1
      omega
    linarith
  have hdm : 0 ≤ d m := hdk.trans (hdec m k le_rfl hmk le_rfl)
  obtain ⟨hTm,ham,hdmb⟩ := hP m hm1 hup hdm
  have hδm := hMδ m hmM
  let len := k+1-m
  have hlen : len ≤ k := by omega
  have htel : T k-T (m-1) = ∑ j ∈ Finset.Icc m k,d j := by
    have h := state_diff_sum_Ioc (f:=T) (g:=d) (show m-1 ≤ k by omega)
      (fun j hj => by
        have hj1 : 1 ≤ j := by have := (Finset.mem_Ioc.mp hj).1; omega
        linarith [hTstep j hj1])
    have hI : Finset.Ioc (m-1) k=Finset.Icc m k := by
      ext j
      simp only [Finset.mem_Ioc,Finset.mem_Icc]
      omega
    simpa [hI] using h
  have harea : T k ≤ (len:ℝ)*(2*a m+δ m) := by
    have hs : (∑ j ∈ Finset.Icc m k,d j) ≤ 
        ∑ _j ∈ Finset.Icc m k,(2*a m+δ m) := by
      apply Finset.sum_le_sum
      intro j hj
      have hh := Finset.mem_Icc.mp hj
      exact (hdec m j le_rfl hh.1 hh.2).trans hdmb.le
    rw [Finset.sum_const,Nat.card_Icc,nsmul_eq_mul] at hs
    change (∑ j ∈ Finset.Icc m k,d j) ≤ (len:ℝ)*(2*a m+δ m) at hs
    linarith
  have hlenr : (len:ℝ) ≤ (k:ℝ) := by exact_mod_cast hlen
  by_cases hsmall : a m ≤ δ m
  · calc
      T k ≤ (len:ℝ)*(2*a m+δ m) := harea
      _ ≤ (len:ℝ)*ε := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (k:ℝ)*ε := mul_le_mul_of_nonneg_right hlenr hε.le
      _ = _ := by ring
  · have hlarge : δ m < a m := lt_of_not_ge hsmall
    let h := ⌊δ m*(m:ℝ)/a m⌋₊
    have hwin : ¬ m+h ≤ k := by
      intro hh
      have hfall' := hfall m (m+h) le_rfl (by omega) hh
      have hI : Finset.Ioc m (m+h)=Finset.Icc (m+1) (m+h) := by
        ext j
        simp only [Finset.mem_Ioc,Finset.mem_Icc]
        omega
      rw [hI] at hfall'
      change d (m+h)-d m = -forwardWindow a m (δ m) at hfall'
      have hf := hMF m hmM ham
      have hdpost : 0 ≤ d (m+h) := hdk.trans
        (hdec (m+h) k (by omega) hh le_rfl)
      linarith
    have hlenh : len ≤ h := by omega
    have hlenhr : (len:ℝ) ≤ (h:ℝ) := by exact_mod_cast hlenh
    have hfloor : (h:ℝ) ≤ δ m*(m:ℝ)/a m :=
      Nat.floor_le (div_nonneg (mul_nonneg (hδ m).le (by positivity)) ham.le)
    have hmkr : (m:ℝ) ≤ (k:ℝ) := by exact_mod_cast hmk
    calc
      T k ≤ (len:ℝ)*(2*a m+δ m) := harea
      _ ≤ (len:ℝ)*(3*a m) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (h:ℝ)*(3*a m) := mul_le_mul_of_nonneg_right hlenhr (by positivity)
      _ ≤ (δ m*(m:ℝ)/a m)*(3*a m) :=
        mul_le_mul_of_nonneg_right hfloor (by positivity)
      _ = (3*δ m)*(m:ℝ) := by field_simp [ham.ne']
      _ ≤ ε*(m:ℝ) := mul_le_mul_of_nonneg_right hδm (by positivity)
      _ ≤ ε*(k:ℝ) := mul_le_mul_of_nonneg_left hmkr hε.le

end ErdosHanani1962
