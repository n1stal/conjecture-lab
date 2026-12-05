module
public import RootSumEqualityGeometry
public import RootSumKernelEquality
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

@[expose] public section
noncomputable section
namespace Erdos1976RootSum
open Real Finset Polynomial
open scoped BigOperators

/-- All distinct equally powered unit roots give precisely a rotated
regular polygon polynomial, not merely a surrogate distribution. -/
theorem regular_roots_polynomial {n : ℕ} (hn : 0<n) (a : Fin n→ℂ)
    (ha : ∀i,‖a i‖=1) (hinj : Function.Injective a)
    (hpow : ∀i j,(a i)^n=(a j)^n) :
    ∃ c : ℂ,‖c‖=1 ∧ rootPolynomial a=X^n-C c := by
  let i0 : Fin n := ⟨0,hn⟩
  let c := (a i0)^n
  have hc : ‖c‖=1 := by simp [c,norm_pow,ha i0]
  let P := rootPolynomial a
  let Q : ℂ[X] := X^n-C c
  have hp : IsMonicOfDegree P n := ⟨rootPolynomial_natDegree a,rootPolynomial_monic a⟩
  have hq : IsMonicOfDegree Q n := ⟨natDegree_X_pow_sub_C _,monic_X_pow_sub_C _ (ne_of_gt hn)⟩
  have hd : (P-Q).natDegree<Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact hp.natDegree_sub_lt (ne_of_gt hn) hq
  have he (i : Fin n) : (P-Q).eval (a i)=0 := by
    dsimp [P,Q]
    rw [eval_sub,rootPolynomial_eval_root,eval_sub,eval_pow,eval_X,eval_C]
    change 0-((a i)^n-(a i0)^n)=0
    rw [hpow i i0,sub_self,sub_zero]
  exact ⟨c,hc,sub_eq_zero.mp (eq_zero_of_natDegree_lt_card_of_eval_eq_zero (P-Q) hinj he hd)⟩

/-- Exact equality classification in every degree at least two. -/
theorem root_boundary_sum_eq_iff {n : ℕ} (hn : 2≤n) (a : Fin n→ℂ)
    {t : ℝ} (ht : 0<t) (ht1 : t≤1) (ha : ∀i,‖a i‖≤1) :
    ((∑i,rootLevelDistance a t i)=(n:ℝ)*((1+t)^(1/(n:ℝ))-1)) ↔
      (∃c:ℂ,‖c‖=1 ∧ rootPolynomial a=X^n-C c) := by
  have hpos : 0<n := by omega
  constructor
  · intro he
    rw [←sharpRadius_eq_rpow n ht] at he
    obtain ⟨_,huniform,hunit'⟩ :=
      root_sum_under_bound hpos a ht ht1 ha he.le
    have hunit := hunit' hn
    let δ := sharpRadius n t
    let β := log (1+δ)/2
    have hδ : 0<δ := sharpRadius_pos hpos ht
    have hβ : 0<β := div_pos (log_pos (by linarith : 1<1+δ)) (by norm_num)
    have hdisFact : distanceFactor β=δ := by
      rw [distanceFactor_eq_radial]
      unfold radial
      dsimp [β]
      rw [show 2*(log (1+δ)/2)=log (1+δ) by ring,exp_log (by linarith : 0<1+δ)]
      ring
    have hpowFact : t=distanceFactor ((n:ℝ)*β) := by
      rw [distanceFactor_eq_radial]
      unfold radial
      have hExp : exp (2*((n:ℝ)*β))=(1+δ)^n := by
        calc
          _ = exp ((n:ℝ)*log (1+δ)) := by
            congr 1
            dsimp [β]
            ring
          _ = (exp (log (1+δ)))^n := Real.exp_nat_mul _ n
          _ = _ := by rw [exp_log (by linarith : 0<1+δ)]
      rw [hExp,sharpRadius_power hpos ht]
      ring
    obtain ⟨b,hb,hlevel⟩ := rootLevelDistance_attained hpos a ht
    have hdis (i : Fin n) : ‖b i-a i‖=distanceFactor β := by rw [hb i,huniform i,hdisFact]
    have hAng := uniform_level_equality_angular hpos a b hβ ht hunit hdis hlevel hpowFact
    have hK := angular_equality_kernel hpos a (fun _=>β) hunit (fun _=>hβ) hAng
    let ρ := exp (-β)
    let z : Fin n→ℂ := fun i=>(ρ:ℂ)*a i
    have hρ0 : 0<ρ := exp_pos _
    have hρ1 : ρ<1 := exp_lt_one_iff.mpr (neg_neg_of_pos hβ)
    have hzNorm (i : Fin n) : ‖z i‖=ρ := by
      change ‖(ρ:ℂ)*a i‖=ρ
      rw [norm_mul,hunit i,mul_one,Complex.norm_of_nonneg hρ0.le]
    have hK' : (∏i,∏j,‖1-z i*star (z j)‖)=∏ i, (1-‖z i‖^(2*n)) := hK
    obtain ⟨hinj,hpowers⟩ :=
      variable_kernel_eq_forces_regular hn z ⟨ρ,hρ0,hρ1,hzNorm⟩ hK'
    have hAinj : Function.Injective a := by
      intro i j hij
      apply hinj
      simp [z,hij]
    have hApow (i j : Fin n) : (a i)^n=(a j)^n := by
      apply mul_left_cancel₀ (pow_ne_zero n (Complex.ofReal_ne_zero.mpr hρ0.ne'))
      have h := hpowers i j
      dsimp [z] at h
      simpa only [mul_pow] using h
    exact regular_roots_polynomial hpos a hunit hAinj hApow
  · rintro ⟨c,hc,hP⟩
    simp_rw [regular_polygon_root_distance hpos a hc hP ht,sharpRadius_eq_rpow n ht]
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

#print axioms root_boundary_sum_eq_iff

end Erdos1976RootSum
