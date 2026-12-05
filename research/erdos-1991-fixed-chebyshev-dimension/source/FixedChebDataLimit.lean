module
public import FixedChebTransfer
public import FitHausdorffCos

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.FixedCheb
open Polynomial Finset Set Filter MeasureTheory
open scoped BigOperators Topology Classical Polynomial ENNReal NNReal
set_option maxHeartbeats 600000

private def prefixTotal (g : ℕ → ℝ) (M : ℕ) := ∑ q ∈ Finset.range M, g (q+1)

private theorem partial_shift (g : ℕ → ℝ) {N : ℕ} (hN : 0<N) (r : ℕ) :
    prefixTotal g (N-1+r) = prefixTotal g (N-1) + ∑ q ∈ range r, g (N+q) := by
  unfold prefixTotal
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  congr 1
  omega

/-- All signed prefixes are essential: endpoints alone do not control the arithmetic means. -/
theorem dyadic_glue (g e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hB : ∀ k r : ℕ, r ≤ 2^k →
      |∑ q ∈ range r,g (2^k+q)| ≤ (2:ℝ)^k * e k) :
    Tendsto (fun M => (∑ q ∈ range M,g (q+1))/(M:ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨j,hj⟩ := Metric.tendsto_atTop.mp he (ε/4) (by linarith)
  have he' (k : ℕ) (hk : j ≤ k) : e k ≤ ε/4 := by
    have h := hj k hk
    rw [Real.dist_eq,sub_zero] at h
    exact (le_abs_self _).trans h.le
  let A := |prefixTotal g (2^j-1)|
  have hfull (k : ℕ) (hk : j ≤ k) : |prefixTotal g (2^k-1)| ≤ A + (ε/4)*(2:ℝ)^k := by
    induction k,hk using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (by positivity)
    | succ k hk ih =>
      have hn : 0 < (2:ℕ)^k := by positivity
      have hh : (2:ℕ)^(k+1)-1 = 2^k-1+2^k := by rw [pow_succ]; omega
      rw [hh, partial_shift g hn, pow_succ]
      have h := (hB k (2^k) le_rfl).trans
        (mul_le_mul_of_nonneg_left (he' k hk) (by positivity))
      exact (abs_add_le _ _).trans (by linarith)
  obtain ⟨m, hm⟩ := exists_nat_gt (4*A/ε)
  refine ⟨max m (2^j), ?_⟩
  intro M hM
  have hjM : 2^j ≤ M := (le_max_right _ _).trans hM
  have hz : 0 < M := lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^j) hjM
  let k := Nat.log 2 M
  have hkj : j ≤ k := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hz.ne').2 hjM
  have hn := Nat.pow_log_le_self 2 hz.ne'
  change 2^k ≤ M at hn
  have hm' := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
  change M < 2^(k+1) at hm'
  rw [pow_succ] at hm'
  let r := M+1-2^k
  have h2 : 0 < (2:ℕ)^k := by positivity
  have hr : r ≤ 2^k := by dsimp [r]; omega
  have Hid : 2^k-1+r=M := by dsimp [r]; omega
  have hlast := (hB k r hr).trans
    (mul_le_mul_of_nonneg_left (he' k hkj) (by positivity))
  have hs : |prefixTotal g M| ≤ A + (ε/2)*(2:ℝ)^k := by
    rw [←Hid,partial_shift g h2]
    exact (abs_add_le _ _).trans (by linarith [hfull k hkj])
  have hrM : 0<(M:ℝ) := by exact_mod_cast hz
  have hA : 4*A/ε<(M:ℝ) := hm.trans_le (by exact_mod_cast ((le_max_left _ _).trans hM : m≤M))
  have hA' := (div_lt_iff₀ hε).mp hA
  have hnR : (2:ℝ)^k ≤ (M:ℝ) := by exact_mod_cast hn
  change dist (prefixTotal g M/(M:ℝ)) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hrM]
  apply (div_lt_iff₀ hrM).2
  have h := mul_le_mul_of_nonneg_left hnR (show 0≤ε/2 by linarith)
  nlinarith [mul_pos hrM hε]

def ConvSet (f : C(Domain,ℝ)) : Set ℝ :=
  {z | ∃ x : Domain, (x:ℝ)=z ∧ Tendsto (fun M=>fixedMean M f x) atTop (𝓝 (f x))}

def RowsDimProperty : Prop :=
  ∀ (u : Data), BoundedData u → ∀ a b s : ℝ, 0<a → a<b → b<Real.pi → 0<s → s<1 →
    ∃ K : Set ℝ, K⊆Icc a b ∧ ENNReal.ofReal s≤dimH K ∧
      ∃ C : ℝ, ∀ t∈K, ∀ k r : ℕ, r≤2^k → |pref (2^k) r (fun n=>rowEval u n t)|≤C

theorem data_to_angular (bound : RowsDimProperty) (f : C(Domain,ℝ))
    {a b s : ℝ} (ha : 0<a) (hab : a<b) (hb : b<Real.pi) (hs : 0<s) (hs' : s<1) :
    ∃ K : Set ℝ, K⊆Icc a b ∧ ENNReal.ofReal s≤dimH K ∧ Real.cos '' K⊆ConvSet f := by
  obtain ⟨p,hp,hlim⟩ := dyadic_approx f
  obtain ⟨K,hKI,hK,C,hC⟩ := bound (normData f p) (normData_bounded f p) a b s ha hab hb hs hs'
  refine ⟨K,hKI,hK,?_⟩
  rintro z ⟨t,ht,rfl⟩
  let x := cosPoint t
  let g := fun n => interpEval (chebRow n) f x - f x
  have eL : Tendsto (fun k=>(C+1)*scale f p k) atTop (𝓝 0) := by
    simpa using (scale_lim f p hlim).const_mul (C+1)
  have hsum := dyadic_glue g (fun k=>(C+1)*scale f p k) eL
    (fun k r hr => error_block f p hp t C (hC t ht) k r hr)
  refine ⟨x,rfl,?_⟩
  have hadd := hsum.add (tendsto_const_nhds (x:=f x))
  rw [zero_add] at hadd
  apply hadd.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with M hM
  have hn : (M:ℝ)≠0 := by exact_mod_cast (show M≠0 by omega)
  simp only [g,fixedMean,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  field_simp [hn] <;> ring

theorem angular_full_dim (bound : RowsDimProperty) (f : C(Domain,ℝ))
    {a b : ℝ} (ha : 0<a) (hab : a<b) (hb : b<Real.pi) :
    dimH ((Real.cos '' Icc a b) ∩ ConvSet f) = 1 := by
  let S := (Real.cos '' Icc a b) ∩ ConvSet f
  have hlow (s : ℝ) (hs : 0<s) (hs' : s<1) : ENNReal.ofReal s ≤ dimH S := by
    obtain ⟨K,hI,hD,hconv⟩ := data_to_angular bound f ha hab hb hs hs'
    have hK : K⊆Ioo 0 Real.pi := fun t ht=>⟨ha.trans_le (hI ht).1,
      (hI ht).2.trans_lt hb⟩
    rw [← dimH_cos_image_eq hK] at hD
    exact hD.trans (dimH_mono (show Real.cos '' K ⊆ S from
      fun t ht=>⟨Set.image_mono hI ht,hconv ht⟩))
  apply le_antisymm ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ)
  change 1 ≤ dimH S
  by_contra! h
  have hf : dimH S ≠ ⊤ := h.ne_top
  have hd : (dimH S).toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hf (by simp : (1:ℝ≥0∞) ≠ ⊤)).2 h
  obtain ⟨s,hds,hs⟩ := exists_between hd
  have hspos := (ENNReal.toReal_nonneg (a:=dimH S)).trans_lt hds
  have hn := hlow s hspos hs
  rw [← ENNReal.ofReal_toReal hf] at hn
  exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff hspos).2 hds)) hn

/-- Every nonempty open subinterval of the native interpolation domain. -/
theorem open_interval_full_dim (bound : RowsDimProperty) (f : C(Domain,ℝ))
    {v w : ℝ} (hv : -1 ≤ v) (hvw : v<w) (hw : w≤1) :
    dimH (Ioo v w ∩ ConvSet f) = 1 := by
  let l := (2*v+w)/3
  let r := (v+2*w)/3
  have hvl : v<l := by dsimp [l]; linarith
  have hlr : l<r := by dsimp [l,r]; linarith
  have hrw : r<w := by dsimp [r]; linarith
  have hl : l∈Icc (-1:ℝ) 1 := ⟨(hv.trans hvl.le), hlr.le.trans (hrw.le.trans hw)⟩
  have hr : r∈Icc (-1:ℝ) 1 := ⟨hl.1.trans hlr.le,hrw.le.trans hw⟩
  have h := angular_full_dim bound f (Real.arccos_pos.2 (hrw.trans_le hw))
    (Real.strictAntiOn_arccos hl hr hlr) (Real.arccos_lt_pi.2 (hv.trans_lt hvl))
  apply le_antisymm ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ)
  rw [← h]
  apply dimH_mono
  rintro z ⟨⟨t,ht,rfl⟩,hc⟩
  have ht0 : t ∈ Icc 0 Real.pi := ⟨(Real.arccos_nonneg r).trans ht.1,
    ht.2.trans (Real.arccos_le_pi l)⟩
  have hcl := Real.strictAntiOn_cos.antitoneOn ht0
    (show Real.arccos l ∈ Icc 0 Real.pi from ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩) ht.2
  have hcr := Real.strictAntiOn_cos.antitoneOn
    (show Real.arccos r ∈ Icc 0 Real.pi from ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩) ht0 ht.1
  rw [Real.cos_arccos hl.1 hl.2] at hcl
  rw [Real.cos_arccos hr.1 hr.2] at hcr
  exact ⟨⟨hvl.trans_le hcl,hcr.trans_lt hrw⟩,hc⟩
end Erdos1991Cesaro.FixedCheb
