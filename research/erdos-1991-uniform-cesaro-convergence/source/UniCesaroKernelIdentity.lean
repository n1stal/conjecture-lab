module
public import UniCesaroIdeal
public import UniCesaroAbelBase
public import UniCesaroBumpAlias
public import UniCesaroBumpQuadrature

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.Uniform
open Finset Set Real Filter Polynomial
open scoped BigOperators Classical Topology Polynomial

/-- For a positive-half-circle angle, only the n local bump centers
can contribute. Reflection will be in the target angle, avoiding any
change of the actual pool. -/
def localKernel {a : ℝ} (w : SmoothBump a) (n : ℕ) (θ φ : ℝ) : ℂ :=
  ∑ j : Fin n,(w.w ((n:ℝ)*(φ-chebAngle j)/Real.pi):ℂ)*
    ∑ k ∈ Finset.Ioo (-(n:ℤ)) (n:ℤ),
      circlePhase ((k:ℝ)*(θ-chebAngle j))/bumpHat w ((k:ℝ)/(n:ℝ))

def summedAlias {a : ℝ} (w : SmoothBump a) (n : ℕ) (θ φ : ℝ) : ℂ :=
  ∑' ℓ : ℤ, aliasRow n ℓ (aliasCoeff w ℓ) θ φ

theorem sum_int_Ico_fin {A : Type*} [AddCommMonoid A] (n : ℕ) (F : ℤ→A) :
    ∑ j ∈ Finset.Ico (0:ℤ) (n:ℤ),F j=∑ j:Fin n,F (j.val:ℤ) := by
  rw [Int.Ico_eq_finset_map,Finset.sum_map]
  simp only [sub_zero,Int.toNat_natCast,Function.Embedding.trans_apply,Nat.castEmbedding_apply,
    addLeftEmbedding_apply,zero_add]
  symm
  exact Fin.sum_univ_eq_sum_range (fun j:ℕ=>F (j:ℤ)) n

theorem bump_local_period {a : ℝ} (w : SmoothBump a) (ha : a<1/4)
    {n : ℕ} (hn : 0<n) {φ : ℝ} (hφ : φ∈Set.Icc 0 Real.pi) (v : ℝ) :
    (∑ j:Fin n,(w.w ((n:ℝ)*(φ-chebAngle j)/Real.pi):ℂ)*
      Complex.exp ((↑(Real.pi*v*((n:ℝ)*(φ-chebAngle j)/Real.pi)))*Complex.I)) =
    ∑' j:ℤ,(w.w ((n:ℝ)*φ/Real.pi-1/2-(j:ℝ)):ℂ)*
      Complex.exp (↑(Real.pi*v*((n:ℝ)*φ/Real.pi-1/2-(j:ℝ)))*Complex.I) := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  let s : ℝ := (n:ℝ)*φ/Real.pi-1/2
  have hs : -1/2≤s ∧ s≤(n:ℝ)-1/2 := by
    dsimp [s]
    have hlo : 0≤(n:ℝ)*φ/Real.pi := div_nonneg (mul_nonneg hnR.le hφ.1) Real.pi_pos.le
    have hhi : (n:ℝ)*φ/Real.pi≤(n:ℝ) := by
      apply (div_le_iff₀ Real.pi_pos).2
      exact mul_le_mul_of_nonneg_left hφ.2 hnR.le
    constructor <;> linarith
  let F : ℤ→ℂ := fun j=>(w.w (s-(j:ℝ)):ℂ)*
    Complex.exp (↑(Real.pi*v*(s-(j:ℝ)))*Complex.I)
  have hfinite : (∑' j:ℤ,F j)=∑j∈Finset.Ico (0:ℤ) (n:ℤ),F j := by
    apply tsum_eq_sum
    intro j hj
    have hcases : j<0 ∨ (n:ℤ)≤j := by
      simp only [Finset.mem_Ico,not_and_or,not_le,not_lt] at hj
      exact hj
    have hgap : a≤|s-(j:ℝ)| := by
      rcases hcases with hj'|hj'
      · have hjR : (j:ℝ)≤-1 := by exact_mod_cast (show j≤-1 by omega)
        have hpos : 1/2≤s-(j:ℝ) := by linarith [hs.1]
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have hjR : (n:ℝ)≤(j:ℝ) := by exact_mod_cast hj'
        have hneg : s-(j:ℝ)≤-1/2 := by linarith [hs.2]
        rw [abs_of_nonpos (by linarith)]
        linarith
    simp [F,w.outside _ hgap]
  change _=(∑' j:ℤ,F j)
  rw [hfinite,sum_int_Ico_fin]
  apply Finset.sum_congr rfl
  intro j _
  have he : (n:ℝ)*(φ-chebAngle j)/Real.pi=s-(j.val:ℝ) := by
    unfold chebAngle
    dsimp [s]
    field_simp [hnR.ne',Real.pi_ne_zero] <;> ring
  simp only [F,Int.cast_natCast,he]

theorem phase_midpoint_alias (n : ℕ) (φ : ℝ) (ℓ : ℤ) :
    Complex.exp (↑(-2*Real.pi*(ℓ:ℝ)*((n:ℝ)*φ/Real.pi-1/2))*Complex.I)
     = (-1:ℂ)^ℓ * circlePhase (-2*(ℓ:ℝ)*(n:ℝ)*φ) := by
  unfold circlePhase
  have he : (↑(-2*Real.pi*(ℓ:ℝ)*((n:ℝ)*φ/Real.pi-1/2)):ℂ)*Complex.I =
      (ℓ:ℂ)*(Real.pi*Complex.I)+
        Complex.I*((-2*(ℓ:ℝ)*(n:ℝ)*φ:ℝ):ℂ) := by
    push_cast
    field_simp [show (Real.pi:ℂ)≠0 by exact_mod_cast Real.pi_ne_zero]
    ring
  rw [he,Complex.exp_add,Complex.exp_int_mul,Complex.exp_pi_mul_I]

theorem local_frequency_eq_alias {a : ℝ} (w : SmoothBump a)
    (ha : a<1/4) {n : ℕ} (hn:0<n) {φ : ℝ} (hφ:φ∈Set.Icc 0 Real.pi)
    (θ : ℝ) (k : ℤ) :
    (∑ j:Fin n,(w.w ((n:ℝ)*(φ-chebAngle j)/Real.pi):ℂ)*
      (circlePhase ((k:ℝ)*(θ-chebAngle j))/bumpHat w ((k:ℝ)/(n:ℝ)))) =
    ∑' ℓ:ℤ, circlePhase (-2*(ℓ:ℝ)*(n:ℝ)*φ)*
      (aliasCoeff w ℓ ((k:ℝ)/(n:ℝ))*circlePhase ((k:ℝ)*(θ-φ))) := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  let v : ℝ := (k:ℝ)/(n:ℝ)
  let s : ℝ := (n:ℝ)*φ/Real.pi-1/2
  have hfactor : ∀ j:Fin n, circlePhase ((k:ℝ)*(θ-chebAngle j)) =
       circlePhase ((k:ℝ)*(θ-φ)) *
       Complex.exp (↑(Real.pi*v*((n:ℝ)*(φ-chebAngle j)/Real.pi))*Complex.I) := by
    intro j
    rw [show Complex.exp (↑(Real.pi*v*((n:ℝ)*(φ-chebAngle j)/Real.pi))*Complex.I) =
      circlePhase (Real.pi*v*((n:ℝ)*(φ-chebAngle j)/Real.pi)) by unfold circlePhase; rw [mul_comm]]
    rw [←circlePhase_add]
    congr 1
    dsimp [v]
    field_simp [hnR.ne',Real.pi_ne_zero]
    ring
  calc
    _=(circlePhase ((k:ℝ)*(θ-φ))/bumpHat w v)*
         (∑ j:Fin n,(w.w ((n:ℝ)*(φ-chebAngle j)/Real.pi):ℂ)*
            Complex.exp (↑(Real.pi*v*((n:ℝ)*(φ-chebAngle j)/Real.pi))*Complex.I)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hfactor]
      change _ = _
      ring
    _=(circlePhase ((k:ℝ)*(θ-φ))/bumpHat w v)*
         (∑' j:ℤ,(w.w (s-(j:ℝ)):ℂ)*Complex.exp (↑(Real.pi*v*(s-(j:ℝ)))*Complex.I)) := by
      rw [bump_local_period w ha hn hφ]
    _=(circlePhase ((k:ℝ)*(θ-φ))/bumpHat w v)*
         (∑' ℓ:ℤ,bumpHat w (v+2*(ℓ:ℝ))*
             Complex.exp (↑(-2*Real.pi*(ℓ:ℝ)*s)*Complex.I)) := by rw [bumpAlias]
    _=_ := by
      rw [←tsum_mul_left]
      apply tsum_congr
      intro ℓ
      dsimp [s]
      rw [phase_midpoint_alias]
      unfold aliasCoeff
      dsimp [v]
      ring

theorem int_freq_abs_le {n : ℕ} (hn:0<n) {k:ℤ}
    (hk:k∈Finset.Ioo (-(n:ℤ)) (n:ℤ)) : |(k:ℝ)/(n:ℝ)|≤1 := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hk' := Finset.mem_Ioo.mp hk
  rw [abs_div,abs_of_pos hnR]
  apply (div_le_one hnR).2
  apply abs_le.mpr
  exact ⟨by exact_mod_cast hk'.1.le,by exact_mod_cast hk'.2.le⟩

theorem alias_term_summable {a : ℝ} (w : SmoothBump a)
    (L : ℤ→ℝ) (hL : Summable L)
    (hb : ∀ ℓ v,|v|≤1 → ‖aliasCoeff w ℓ v‖≤L ℓ)
    {n : ℕ} (hn:0<n) (θ φ:ℝ) (k:ℤ)
    (hk:k∈Finset.Ioo (-(n:ℤ)) (n:ℤ)) :
    Summable (fun ℓ:ℤ=>circlePhase (-2*(ℓ:ℝ)*(n:ℝ)*φ)*
       (aliasCoeff w ℓ ((k:ℝ)/(n:ℝ))*circlePhase ((k:ℝ)*(θ-φ)))) := by
  apply hL.of_norm_bounded
  intro ℓ
  simp only [norm_mul,circlePhase_norm,one_mul,mul_one]
  exact hb ℓ _ (int_freq_abs_le hn hk)

theorem localKernel_eq_alias {a : ℝ} (w : SmoothBump a)
    (ha:a<1/4) (L : ℤ→ℝ) (hL:Summable L)
    (hb:∀ ℓ v,|v|≤1 → ‖aliasCoeff w ℓ v‖≤L ℓ)
    {n:ℕ} (hn:0<n) (θ:ℝ) {φ:ℝ} (hφ:φ∈Set.Icc 0 Real.pi) :
    localKernel w n θ φ=summedAlias w n θ φ := by
  unfold localKernel summedAlias aliasRow aliasKernel
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _=∑ k∈Finset.Ioo (-(n:ℤ)) (n:ℤ),∑' ℓ:ℤ,
        circlePhase (-2*(ℓ:ℝ)*(n:ℝ)*φ)*
        (aliasCoeff w ℓ ((k:ℝ)/(n:ℝ))*circlePhase ((k:ℝ)*(θ-φ))) := by
      apply Finset.sum_congr rfl
      intro k _
      exact local_frequency_eq_alias w ha hn hφ θ k
    _=_ := by
      rw [Summable.tsum_finsetSum]
      intro k hk
      exact alias_term_summable w L hL hb hn θ φ k hk

#print axioms localKernel_eq_alias
end Erdos1991Cesaro.Uniform
