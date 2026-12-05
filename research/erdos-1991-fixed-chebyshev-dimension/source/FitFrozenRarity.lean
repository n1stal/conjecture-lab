module
public import FitFrozenOrtho
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.FixedCheb
open Set MeasureTheory
open scoped BigOperators Classical

/-- Uniform mesh in a nondegenerate interval. -/
def freezeCenter (a b : ℝ) (M i : ℕ) : ℝ := a+(b-a)*(i:ℝ)/(M:ℝ)

/-- Each point has a mesh point to its right within one mesh spacing. -/
theorem center_mesh {a b x : ℝ} (hab : a<b) (hx : x∈Icc a b)
    {M : ℕ} (hM : 0<M) :
    ∃ i≤M, freezeCenter a b M i ∈ Icc a b ∧
      |freezeCenter a b M i-x| ≤ (b-a)/(M:ℝ) := by
  have hM' : (0:ℝ)<M := by exact_mod_cast hM
  have hba : 0<b-a := sub_pos.mpr hab
  let z : ℝ := (M:ℝ)*(x-a)/(b-a)
  have hxa0 : 0≤x-a := sub_nonneg.mpr hx.1
  have hz0 : 0≤z := by dsimp [z]; positivity
  have hzM : z≤(M:ℝ) := by
    dsimp [z]
    apply (div_le_iff₀ hba).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) hM'.le]
  let i : ℕ := ⌈z⌉₊
  have hi : i≤M := Nat.ceil_le.mpr hzM
  have hi' : (i:ℝ)≤M := by exact_mod_cast hi
  have hlow : z≤(i:ℝ) := Nat.le_ceil z
  have hhigh : (i:ℝ)<z+1 := Nat.ceil_lt_add_one hz0
  refine ⟨i,hi,⟨?_,?_⟩,?_⟩
  · unfold freezeCenter
    have hnon : 0≤(b-a)*(i:ℝ)/(M:ℝ) := by positivity
    linarith
  · unfold freezeCenter
    have hh : (b-a)*(i:ℝ)/(M:ℝ) ≤ b-a := by
      apply (div_le_iff₀ hM').2
      nlinarith [mul_nonneg (sub_nonneg.mpr hi') hba.le]
    linarith
  · have hxa : x≤freezeCenter a b M i := by
      dsimp [z] at hlow
      unfold freezeCenter
      have h1 := (div_le_iff₀ hba).1 hlow
      have h2 : x-a≤(b-a)*(i:ℝ)/(M:ℝ) := by
        apply (le_div_iff₀ hM').2
        simpa [mul_comm] using h1
      linarith
    rw [abs_of_nonneg (sub_nonneg.mpr hxa)]
    suffices (b-a)*(i:ℝ) ≤ (M:ℝ)*(x-a)+(b-a) by
      unfold freezeCenter
      apply (sub_le_iff_le_add).2
      have hh : (b-a)*(i:ℝ)/(M:ℝ) ≤ x-a+(b-a)/(M:ℝ) := by
        apply (div_le_iff₀ hM').2
        have eq : (x-a+(b-a)/(M:ℝ))*(M:ℝ) =
            (M:ℝ)*(x-a)+(b-a) := by field_simp <;> ring
        rw [eq]
        exact this
      linarith
    dsimp [z] at hhigh
    have h := (lt_div_iff₀ hba).1
      (show (i:ℝ)-1 < (M:ℝ)*(x-a)/(b-a) by linarith)
    nlinarith

/-- Integral prefix lengths on a mesh. The upper rounding followed by lower
rounding makes the estimate valid even if M>N. -/
def freezeEnd (N M i : ℕ) : ℕ := ⌊(i:ℝ)*(N:ℝ)/(M:ℝ)⌋₊

theorem endpoint_mesh {N M m : ℕ} (hN : 0<N) (hM : 0<M) (hm : m≤N) :
    ∃ i≤M, m≤freezeEnd N M i ∧ freezeEnd N M i≤N ∧
      (freezeEnd N M i:ℝ)-(m:ℝ) ≤ (N:ℝ)/(M:ℝ) := by
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have hM' : (0:ℝ)<M := by exact_mod_cast hM
  have hm' : (m:ℝ)≤N := by exact_mod_cast hm
  let z : ℝ := (m:ℝ)*(M:ℝ)/(N:ℝ)
  have hz0 : 0≤z := by dsimp [z]; positivity
  have hzM : z≤(M:ℝ) := by
    dsimp [z]
    apply (div_le_iff₀ hN').2
    nlinarith [mul_nonneg (sub_nonneg.mpr hm') hM'.le]
  let i : ℕ := ⌈z⌉₊
  have hi : i≤M := Nat.ceil_le.mpr hzM
  have hi' : (i:ℝ)≤M := by exact_mod_cast hi
  have hlow : z≤(i:ℝ) := Nat.le_ceil z
  have hhigh : (i:ℝ)<z+1 := Nat.ceil_lt_add_one hz0
  let p : ℝ := (i:ℝ)*(N:ℝ)/(M:ℝ)
  have hp0 : 0≤p := by dsimp [p]; positivity
  have hmp : (m:ℝ)≤p := by
    dsimp [p,z] at *
    apply (le_div_iff₀ hM').2
    have hh := (div_le_iff₀ hN').1 hlow
    simpa [mul_comm] using hh
  have hpN : p≤(N:ℝ) := by
    dsimp [p]
    apply (div_le_iff₀ hM').2
    nlinarith [mul_nonneg (sub_nonneg.mpr hi') hN'.le]
  have hpclose : p < (m:ℝ)+(N:ℝ)/(M:ℝ) := by
    dsimp [p,z] at *
    have h := (lt_div_iff₀ hN').1
      (show (i:ℝ)-1 < (m:ℝ)*(M:ℝ)/(N:ℝ) by linarith)
    apply (div_lt_iff₀ hM').2
    have hEq : ((m:ℝ)+(N:ℝ)/(M:ℝ))*(M:ℝ)=(m:ℝ)*(M:ℝ)+(N:ℝ) := by
      field_simp <;> ring
    rw [hEq]
    nlinarith
  refine ⟨i,hi,Nat.le_floor hmp,Nat.floor_le_of_le hpN,?_⟩
  change (⌊p⌋₊:ℝ)-(m:ℝ) ≤ (N:ℝ)/(M:ℝ)
  linarith [Nat.floor_le hp0]

/-- Uniform bound for the difference of two prefixes when p≥m. -/
theorem pref_tail_bound {N m p : ℕ} (hN : 0<N) (hmp : m≤p) (hp : p≤N)
    (g : ℕ→ℝ) {C : ℝ} (hC : 0≤C)
    (hg : ∀ n, N≤n → n<2*N → |g n|≤C) :
    |pref N p g - pref N m g| ≤ ((p:ℝ)-(m:ℝ))*C/(N:ℝ) := by
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have hsum := Finset.sum_range_add_sum_Ico (fun q => g (N+q)) hmp
  have hd : (∑ q ∈ Finset.range p, g (N+q)) -
      (∑ q ∈ Finset.range m, g (N+q)) =
      ∑ q ∈ Finset.Ico m p, g (N+q) := by linarith
  unfold pref
  rw [←sub_div, hd, abs_div, abs_of_pos hN']
  apply (div_le_div_iff_of_pos_right hN').2
  calc
    _ ≤ ∑ q ∈ Finset.Ico m p, |g (N+q)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ Finset.Ico m p, C := by
      apply Finset.sum_le_sum
      intro q hq
      have hh := Finset.mem_Ico.mp hq
      exact hg _ (by omega) (by omega)
    _ = _ := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hmp]

/-- One spatial freezing changes every block prefix by at most L|t-s|. -/
theorem freeze_space_bound {N m : ℕ} (hN : 0<N) (hm : m≤N)
    (H : ℕ→ℝ→ℝ) (s t L : ℝ) (hL : 0≤L)
    (hH : ∀ n, N≤n → n<2*N → |H n t-H n s|≤L*|t-s|) :
    |shellPref N m H t-frozenPrefix N m H s t| ≤ L*|t-s| := by
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  unfold shellPref frozenPrefix pref
  rw [←sub_div, ←Finset.sum_sub_distrib, abs_div, abs_of_pos hN']
  apply (div_le_iff₀ hN').2
  calc
    _ ≤ ∑ i ∈ Finset.range m,
      |Real.cos (((N+i:ℕ):ℝ)*t)*H (N+i) t -
       Real.cos (((N+i:ℕ):ℝ)*t)*H (N+i) s| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range m, L*|t-s| := by
      apply Finset.sum_le_sum
      intro i hi
      have hii := Finset.mem_range.mp hi
      rw [←mul_sub, abs_mul]
      calc
        _ ≤ 1*(L*|t-s|) := mul_le_mul (Real.abs_cos_le_one _)
          (hH _ (by omega) (by omega)) (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    _ = (m:ℝ)*(L*|t-s|) := by simp
    _ ≤ (L*|t-s|)*(N:ℝ) := by
      rw [mul_comm (L*|t-s|)]
      gcongr

/-- Normalized signed block prefixes inherit an O(N) Lipschitz estimate. -/
theorem shellPref_lip {N m : ℕ} (hN : 0<N) (hm : m≤N)
    (H : ℕ→ℝ→ℝ) (s t C L : ℝ) (hC : 0≤C) (hL : 0≤L)
    (hsize : ∀ n, N≤n → n<2*N → |H n s|≤C)
    (hlip : ∀ n, N≤n → n<2*N → |H n t-H n s|≤L*|t-s|) :
    |shellPref N m H t-shellPref N m H s| ≤
      (2*(N:ℝ)*C+L)*|t-s| := by
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  unfold shellPref pref
  rw [←sub_div, ←Finset.sum_sub_distrib, abs_div, abs_of_pos hN']
  apply (div_le_iff₀ hN').2
  calc
    _ ≤ ∑ i ∈ Finset.range m,
      |Real.cos (((N+i:ℕ):ℝ)*t)*H (N+i) t -
       Real.cos (((N+i:ℕ):ℝ)*s)*H (N+i) s| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range m, (2*(N:ℝ)*C+L)*|t-s| := by
      apply Finset.sum_le_sum
      intro i hi
      have hii := Finset.mem_range.mp hi
      let n : ℕ := N+i
      have hn : N≤n := by dsimp [n]; omega
      have hn' : n<2*N := by dsimp [n]; omega
      have hnR : (n:ℝ)≤2*(N:ℝ) := by exact_mod_cast hn'.le
      change |Real.cos ((n:ℝ)*t)*H n t-Real.cos ((n:ℝ)*s)*H n s| ≤ _
      have hdecomp : Real.cos ((n:ℝ)*t)*H n t-Real.cos ((n:ℝ)*s)*H n s =
          Real.cos ((n:ℝ)*t)*(H n t-H n s) +
          (Real.cos ((n:ℝ)*t)-Real.cos ((n:ℝ)*s))*H n s := by ring
      rw [hdecomp]
      calc
        _ ≤ |Real.cos ((n:ℝ)*t)*(H n t-H n s)| +
          |(Real.cos ((n:ℝ)*t)-Real.cos ((n:ℝ)*s))*H n s| := abs_add_le _ _
        _ ≤ 1*(L*|t-s|) + ((2*(N:ℝ))*|t-s|)*C := by
          rw [abs_mul, abs_mul]
          apply add_le_add
          · exact mul_le_mul (Real.abs_cos_le_one _) (hlip n hn hn') (abs_nonneg _) zero_le_one
          · apply mul_le_mul _ (hsize n hn hn') (abs_nonneg _) (by positivity)
            calc
              _ ≤ |(n:ℝ)*t-(n:ℝ)*s| := Real.abs_cos_sub_cos_le _ _
              _ = (n:ℝ)*|t-s| := by rw [←mul_sub, abs_mul, abs_of_nonneg (by positivity)]
              _ ≤ _ := by gcongr
        _ = _ := by ring
    _ = (m:ℝ)*((2*(N:ℝ)*C+L)*|t-s|) := by simp
    _ ≤ ((2*(N:ℝ)*C+L)*|t-s|)*(N:ℝ) := by
      rw [mul_comm ((2*(N:ℝ)*C+L)*|t-s|)]
      gcongr

/-- Bad points for literal signed cross-row shell means. -/
def shellBad (a b : ℝ) (N : ℕ) (H : ℕ→ℝ→ℝ) (γ : ℝ) : Set ℝ :=
  {t | t∈Icc a b ∧ ∃ m≤N, γ < |shellPref N m H t| }

/-- Absolute-length version of local rarity. The finite net is built
before orthogonality and all prefix lengths are genuinely covered. -/
theorem frozen_rarity_real {a b C L γ : ℝ} (ha : 0≤a) (hab : a<b)
    (hb : b≤2*Real.pi) (hC : 1≤C) (hL : 0≤L) (hγ : 0<γ) (hγ1 : γ≤1)
    (hwidth : L*(b-a)≤C) {N : ℕ} (hN : 0<N) (H : ℕ→ℝ→ℝ)
    (hsize : ∀ n, N≤n → n<2*N → ∀ t∈Icc a b, |H n t|≤C)
    (hlip : ∀ n, N≤n → n<2*N → ∀ s∈Icc a b, ∀ t∈Icc a b,
      |H n t-H n s|≤L*|t-s|) :
    (volume : Measure ℝ).real (shellBad a b N H γ) ≤
      4*Real.pi*(4*C+2)^2*C^2/((N:ℝ)*γ^4) := by
  classical
  have hC0 : 0≤C := by linarith
  have hba : 0<b-a := sub_pos.mpr hab
  let M : ℕ := ⌈4*C/γ⌉₊
  have hMreal : 4*C/γ≤(M:ℝ) := Nat.le_ceil _
  have hM' : (0:ℝ)<M := lt_of_lt_of_le (by positivity) hMreal
  have hM : 0<M := by exact_mod_cast hM'
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  let Q : Fin (M+1) × Fin (M+1) → Set ℝ := fun ij =>
    {t | t∈Icc 0 (2*Real.pi) ∧ γ/2 <
      |frozenPrefix N (freezeEnd N M ij.2) H (freezeCenter a b M ij.1) t| }
  have hMeshSmall : C/(M:ℝ)≤γ/4 := by
    apply (div_le_iff₀ hM').2
    have h := (div_le_iff₀ hγ).1 hMreal
    linarith
  have hsub : shellBad a b N H γ ⊆ ⋃ ij, Q ij := by
    intro t ht
    obtain ⟨htI,m,hm,hbad⟩ := ht
    obtain ⟨i,hi,hsI,hspace⟩ := center_mesh hab htI hM
    obtain ⟨j,hj,hmj,hjN,hend⟩ := endpoint_mesh hN hM hm
    let s := freezeCenter a b M i
    let p := freezeEnd N M j
    have eq1 := freeze_space_bound hN hm H s t L hL
      (fun n hn hn' => hlip n hn hn' s hsI t htI)
    have eq2 := pref_tail_bound hN hmj hjN (fun n => Real.cos ((n:ℝ)*t)*H n s) hC0
      (fun n hn hn' => by
        rw [abs_mul]
        calc
          _ ≤ 1*C := mul_le_mul (Real.abs_cos_le_one _) (hsize n hn hn' s hsI)
            (abs_nonneg _) zero_le_one
          _ = _ := one_mul _)
    have e1 : |shellPref N m H t-frozenPrefix N m H s t|≤γ/4 := by
      apply eq1.trans
      have hh : |t-s|≤(b-a)/(M:ℝ) := by simpa [s, abs_sub_comm] using hspace
      calc
        _ ≤ L*((b-a)/(M:ℝ)) := mul_le_mul_of_nonneg_left hh hL
        _ = L*(b-a)/(M:ℝ) := by ring
        _ ≤ C/(M:ℝ) := div_le_div_of_nonneg_right hwidth hM'.le
        _ ≤ _ := hMeshSmall
    have e2 : |frozenPrefix N p H s t-frozenPrefix N m H s t|≤γ/4 := by
      apply eq2.trans
      have hp' : (p:ℝ)-(m:ℝ)≤(N:ℝ)/(M:ℝ) := hend
      calc
        _ ≤ ((N:ℝ)/(M:ℝ))*C/(N:ℝ) := by gcongr
        _ = C/(M:ℝ) := by field_simp <;> ring
        _ ≤ _ := hMeshSmall
    have hnear : |shellPref N m H t-frozenPrefix N p H s t|≤γ/2 := by
      calc
        _ ≤ |shellPref N m H t-frozenPrefix N m H s t| +
            |frozenPrefix N m H s t-frozenPrefix N p H s t| := abs_sub_le _ _ _
        _ ≤ _ := by rw [abs_sub_comm (frozenPrefix N m H s t)]; linarith
    have htri : |shellPref N m H t| ≤
        |shellPref N m H t-frozenPrefix N p H s t|+|frozenPrefix N p H s t| :=
      by
        simpa using (abs_add_le (shellPref N m H t-frozenPrefix N p H s t) (frozenPrefix N p H s t))
    apply mem_iUnion.mpr
    refine ⟨(⟨i,by omega⟩,⟨j,by omega⟩),⟨ha.trans htI.1,htI.2.trans hb⟩,?_⟩
    change γ/2 < |frozenPrefix N p H s t|
    linarith
  have hQle : ∀ ij, (volume : Measure ℝ).real (Q ij) ≤
      4*Real.pi*C^2/((N:ℝ)*γ^2) := by
    intro ij
    have hi : (ij.1:ℕ)≤M := by omega
    have hj : (ij.2:ℕ)≤M := by omega
    have hi' : ((ij.1:ℕ):ℝ)≤M := by exact_mod_cast hi
    have hj' : ((ij.2:ℕ):ℝ)≤M := by exact_mod_cast hj
    have hs : freezeCenter a b M ij.1 ∈ Icc a b := by
      unfold freezeCenter
      constructor
      · have h : 0≤(b-a)*((ij.1:ℕ):ℝ)/(M:ℝ) := by positivity
        linarith
      · have h : (b-a)*((ij.1:ℕ):ℝ)/(M:ℝ) ≤ b-a := by
          apply (div_le_iff₀ hM').2
          gcongr
        linarith
    have hp : freezeEnd N M ij.2≤N := by
      unfold freezeEnd
      apply Nat.floor_le_of_le
      apply (div_le_iff₀ hM').2
      nlinarith [mul_nonneg (sub_nonneg.mpr hj') hN'.le]
    have hh := frozen_bad_measure N _ hN hp H _ C (γ/2) hC0 (by positivity)
      (fun n hn hn' => hsize n hn hn' _ hs)
    exact hh.trans_eq (by field_simp <;> ring)
  have hunion : volume (⋃ ij, Q ij) ≠ ⊤ := by
    have hsub2 : (⋃ ij, Q ij) ⊆ Icc 0 (2*Real.pi) := by
      intro t ht
      obtain ⟨ij,hij⟩ := mem_iUnion.mp ht
      exact hij.1
    exact measure_ne_top_of_subset hsub2 isCompact_Icc.measure_ne_top
  have hMup : ((M:ℝ)+1)≤(4*C+2)/γ := by
    have hc := Nat.ceil_lt_add_one (show 0≤4*C/γ by positivity)
    change (M:ℝ)<4*C/γ+1 at hc
    have hg : 4*C/γ+2≤(4*C+2)/γ := by
      have hh : (4*C+2)/γ = 4*C/γ+2/γ := by ring
      rw [hh]
      have h : 2≤2/γ := (le_div_iff₀ hγ).2 (by linarith)
      linarith
    linarith
  calc
    _ ≤ (volume : Measure ℝ).real (⋃ ij, Q ij) := measureReal_mono hsub hunion
    _ ≤ ∑ ij, (volume : Measure ℝ).real (Q ij) := measureReal_iUnion_fintype_le Q
    _ ≤ ∑ _ij : Fin (M+1) × Fin (M+1), 4*Real.pi*C^2/((N:ℝ)*γ^2) :=
      Finset.sum_le_sum fun ij _ => hQle ij
    _ = ((M:ℝ)+1)^2*(4*Real.pi*C^2/((N:ℝ)*γ^2)) := by simp <;> ring_nf <;> simp
    _ ≤ ((4*C+2)/γ)^2*(4*Real.pi*C^2/((N:ℝ)*γ^2)) := by gcongr
    _ = _ := by ring


/-- Dyadic parent lengths convert the absolute rarity to exactly
the relative bound used for bad child counts. -/
theorem dyadic_frozen_rarity (a b C : ℝ) (ha:0<a) (hab:a<b)
    (hb:b<Real.pi) (hC:1≤C) :
    ∃ C0>0, ∀ (k j i:ℕ), j≤k → i<2^(k-j) →
      ∀ (H:ℕ→ℝ→ℝ),
      (∀ n, 2^k≤n → n<2*(2^k) → ∀ t∈Icc a b, |H n t|≤C) →
      (∀ n, 2^k≤n → n<2*(2^k) → ∀ s∈Icc a b, ∀ t∈Icc a b,
        |H n t-H n s| ≤ (C/rad k j)*|t-s|) →
      ∀ γ:ℝ, 0<γ → γ≤1 →
      volume {t | t∈cell a b (k-j) i ∧ ∃ r≤2^k,
        γ < |shellPref (2^k) r H t| } ≤
      ENNReal.ofReal (C0*(b-a)/(2:ℝ)^(k-j) * ((2:ℝ)^j)⁻¹ * (γ⁻¹)^4) := by
  have hba : 0<b-a := sub_pos.mpr hab
  have hC0 : 0<C := by linarith
  let A : ℝ := 4*Real.pi*(4*C+2)^2*C^2
  refine ⟨A/(b-a),by dsimp [A]; positivity,?_⟩
  intro k j i hj hi H hsize hlip γ hγ hγ1
  let N : ℕ := 2^k
  let W : ℝ := (2:ℝ)^(k-j)
  let a' : ℝ := a+(b-a)*(i:ℝ)/W
  let b' : ℝ := a+(b-a)*((i:ℝ)+1)/W
  have hN : 0<N := by dsimp [N]; positivity
  have hW : 0<W := by dsimp [W]; positivity
  have hi' : (i:ℝ)+1≤W := by
    dsimp [W]
    exact_mod_cast (show i+1≤2^(k-j) by omega)
  have hleft : a≤a' := by
    dsimp [a']
    have h : 0≤(b-a)*(i:ℝ)/W := by positivity
    linarith
  have hright : b'≤b := by
    dsimp [b']
    have h : (b-a)*((i:ℝ)+1)/W ≤ b-a := by
      apply (div_le_iff₀ hW).2
      gcongr
    linarith
  have hwidthEq : b'-a'=(b-a)/W := by dsimp [a',b']; ring
  have hab' : a'<b' := by rw [←sub_pos, hwidthEq]; positivity
  have ha' : 0≤a' := ha.le.trans hleft
  have hb' : b'≤2*Real.pi := by linarith [Real.pi_pos]
  have hsubset : Icc a' b' ⊆ Icc a b := fun t ht =>
    ⟨hleft.trans ht.1, ht.2.trans hright⟩
  have hpow : (2:ℝ)^k=W*(2:ℝ)^j := by
    dsimp [W]
    rw [←pow_add, Nat.sub_add_cancel hj]
  have hrad : rad k j=Real.pi/W := by
    unfold rad
    rw [hpow]
    field_simp
  have hL : 0≤C/rad k j := by rw [hrad]; positivity
  have hwidth : (C/rad k j)*(b'-a')≤C := by
    rw [hrad,hwidthEq]
    have heq : (C/(Real.pi/W))*((b-a)/W)=C*(b-a)/Real.pi := by
      field_simp <;> ring
    rw [heq]
    apply (div_le_iff₀ Real.pi_pos).2
    gcongr
    linarith
  have hr := frozen_rarity_real ha' hab' hb' hC hL hγ hγ1 hwidth
    hN H (fun n hn hn' t ht => hsize n hn hn' t (hsubset ht))
    (fun n hn hn' s hs t ht => hlip n hn hn' s (hsubset hs) t (hsubset ht))
  change (volume : Measure ℝ).real (shellBad a' b' N H γ) ≤
    A / ((N:ℝ)*γ^4) at hr
  have hfin : volume (shellBad a' b' N H γ) ≠ ⊤ :=
    measure_ne_top_of_subset (show shellBad a' b' N H γ ⊆ Icc a' b'
      from fun t ht => ht.1) isCompact_Icc.measure_ne_top
  change volume (shellBad a' b' N H γ) ≤ _
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  change (volume : Measure ℝ).real (shellBad a' b' N H γ) ≤ _
  apply hr.trans_eq
  have hNreal : (N:ℝ)=(2:ℝ)^k := by dsimp [N]; norm_cast
  rw [hNreal,hpow]
  change A/(W*(2:ℝ)^j*γ^4) =
    (A/(b-a))*(b-a)/W*((2:ℝ)^j)⁻¹*(γ⁻¹)^4
  field_simp <;> ring

theorem dyadic_shellPref_lip (k j m : ℕ) (hm:m≤2^k)
    (H : ℕ→ℝ→ℝ) (s t C : ℝ) (hC:0≤C)
    (hsize : ∀ n, 2^k≤n → n<2*(2^k) → |H n s|≤C)
    (hlip : ∀ n, 2^k≤n → n<2*(2^k) →
      |H n t-H n s|≤(C/rad k j)*|t-s|) :
    |shellPref (2^k) m H t-shellPref (2^k) m H s| ≤
      (3*C)*(2:ℝ)^k*|t-s| := by
  have hR : 0<rad k j := by unfold rad; positivity
  have h := shellPref_lip (N:=2^k) (by positivity) hm H s t C
    (C/rad k j) hC (by positivity) hsize hlip
  apply h.trans
  have hN : ((2^k:ℕ):ℝ)=(2:ℝ)^k := by norm_cast
  rw [hN]
  have hL : C/rad k j ≤ C*(2:ℝ)^k := by
    unfold rad
    have heq : C/(Real.pi*(2:ℝ)^j/(2:ℝ)^k) =
        C*(2:ℝ)^k/(Real.pi*(2:ℝ)^j) := by
      field_simp
    rw [heq]
    have hp : 1≤Real.pi*(2:ℝ)^j := by
      have hj' : (1:ℝ)≤(2:ℝ)^j := one_le_pow₀ (by norm_num)
      have hpi : 1≤Real.pi := by linarith [Real.pi_gt_three]
      nlinarith [mul_nonneg (sub_nonneg.mpr hpi) (sub_nonneg.mpr hj')]
    calc
      _ ≤ C*(2:ℝ)^k/1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hp
      _ = _ := div_one _
  have hcoeff : 2*(2:ℝ)^k*C+C/rad k j ≤ (3*C)*(2:ℝ)^k := by linarith
  exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)

end Erdos1991Cesaro.FixedCheb

