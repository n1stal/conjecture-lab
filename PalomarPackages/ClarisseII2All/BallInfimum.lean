module
public import RadiusIdentity
public import D5.S3.Quantum.Entanglement.AbsoluteSeparability.GurvitsBarnumBall

@[expose] public section
open Matrix Filter
open scoped Topology BigOperators ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PPTBoundary
noncomputable section

/-- The classical lower bound (Gurvits and Barnum, PRA 66 (2002), 062311),
importing the Omega Institute's prior Apache-2.0 certified finite-PSD-product
separability ball, with an explicit spectral bridge to our pure product rays. -/
theorem classical_separable_of_purity {m n : ℕ} {X : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hD : 1 < ((m*n:ℕ):ℝ)) (hX : X.PosSemidef) (ht : X.trace=1)
    (hp : purity X ≤ (((m*n:ℕ):ℝ)-1)⁻¹) : Separable X := by
  let d : ℝ := Fintype.card (Fin m × Fin n)
  have hd : 1<d := by simpa [d] using hD
  have hp' : purity X ≤ (d-1)⁻¹ := by simpa [d] using hp
  have h' := within_scaled_ball_of_purity hX.isHermitian ht hd hp'
  apply mixedProducts_imp_separable
  exact D5.S3.Quantum.Entanglement.AbsoluteSeparability.GurvitsBarnumBall.separableCone_of_frob_ball
    X hX (d-1)⁻¹ (inv_nonneg.mpr (by linarith)) (by simpa [d] using h')

def PPTEntangled {m n : ℕ} (X : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) : Prop :=
  X.trace = 1 ∧ X.PosSemidef ∧ (HildebrandPhysical.pt X).PosSemidef ∧ ¬ Separable X

def strictPPTEntangled {m n : ℕ} (X : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) : Prop :=
  X.trace = 1 ∧ X.PosDef ∧ (HildebrandPhysical.pt X).PosDef ∧ ¬ Separable X

theorem strictPPTEntangled.ordinary {m n : ℕ} {X : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (h : strictPPTEntangled X) : PPTEntangled X :=
  ⟨h.1,h.2.1.posSemidef,h.2.2.1.posSemidef,h.2.2.2⟩

/-- Actual squared Hilbert–Schmidt distance for trace-one complex matrices relative to the
maximally mixed state. Taking the nonnegative square root gives the physical distance. -/
def distToMixed {m n : ℕ} (X : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :=
  Real.sqrt (hsDistSq X (mixed (Fin m × Fin n)))

theorem purity_gt_classical_ball {m n : ℕ} (hd : 1 < ((m*n:ℕ):ℝ))
    {X : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (h : PPTEntangled X) :
    (((m*n:ℕ):ℝ)-1)⁻¹ < purity X :=
  lt_of_not_ge (fun hh => h.2.2.2 (classical_separable_of_purity hd h.2.1 h.1 hh))

theorem radial_bound_nonattained {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {X : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (h : PPTEntangled X) :
    Real.sqrt ((((m*n:ℕ):ℝ)*(((m*n:ℕ):ℝ)-1))⁻¹) < distToMixed X := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  let d : ℝ := ((m*n:ℕ):ℝ)
  have hd : 1 < d := by
    have hp : 9 ≤ m*n := Nat.mul_le_mul hm hn
    dsimp [d]; exact_mod_cast (show 1 < m*n by omega)
  have he : (d*(d-1))⁻¹ = (d-1)⁻¹ - d⁻¹ := by
    field_simp [show 0<d by linarith,show 0<d-1 by linarith]; ring
  apply Real.sqrt_lt_sqrt (by change 0 ≤ (d*(d-1))⁻¹; positivity)
  rw [hsDistSq_mixed h.2.1.isHermitian h.1]
  simp only [Fintype.card_prod,Fintype.card_fin]
  change (d*(d-1))⁻¹ < purity X - d⁻¹
  rw [he]
  exact sub_lt_sub_right (purity_gt_classical_ball hd h) _

theorem approach_GLBound {α : Type*} {V : α → ℝ} {P Q : α → Prop} {r : ℝ}
    (hsub : ∀ a, Q a → P a) (hstrict : ∀ a, P a → r < V a)
    (f : ℝ → α) (hf : ∀ t, 0<t → 2*t≤1 → Q (f t))
    (hlim : Tendsto (fun t => V (f t)) (𝓝[>] (0:ℝ)) (𝓝 r)) :
    IsGLB (V '' {a | P a}) r ∧ r ∉ V '' {a | P a} ∧
    IsGLB (V '' {a | Q a}) r ∧ r ∉ V '' {a | Q a} := by
  have hl : ∀ R : α → Prop, (∀ a, Q a → R a) → (∀ a, R a → P a) →
      IsGLB (V '' {a | R a}) r ∧ r ∉ V '' {a | R a} := by
    intro R hQR hRP
    have gt : ∀ v ∈ V '' {a | R a}, r<v := by
      rintro _ ⟨a,ha,rfl⟩; exact hstrict a (hRP a ha)
    refine ⟨⟨fun v hv => (gt v hv).le,?_⟩,fun hr => (lt_irrefl r) (gt r hr)⟩
    intro z hz
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin,(show Set.Iio (1/2:ℝ) ∈ 𝓝[>] (0:ℝ) from
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num)))] with t ht hu
    have h1 : 0<t := ht
    have h2 : t<1/2 := hu
    exact hz ⟨f t,hQR _ (hf t h1 (by linarith)),rfl⟩
  have A := hl P hsub (fun _ h => h)
  have B := hl Q (fun _ h => h) hsub
  exact ⟨A.1,A.2,B.1,B.2⟩

/-- Sharp, *unattained* infimum of the physical purity for all PPT entangled states,
and unchanged when both the state and its partial transpose must be positive definite. -/
theorem actual_PPT_entangled_purity_infimum {m n : ℕ} (hm : 3≤m) (hn : 3≤n) :
    let d : ℝ := ((m*n:ℕ):ℝ)
    let P := {X : Matrix (Fin m×Fin n) (Fin m×Fin n) ℂ | PPTEntangled X}
    let Q := {X : Matrix (Fin m×Fin n) (Fin m×Fin n) ℂ | strictPPTEntangled X}
    IsGLB (purity '' P) (d-1)⁻¹ ∧ (d-1)⁻¹ ∉ purity '' P ∧
    IsGLB (purity '' Q) (d-1)⁻¹ ∧ (d-1)⁻¹ ∉ purity '' Q := by
  have hd : 1 < ((m*n:ℕ):ℝ) := by
    have hp : 9 ≤ m*n := Nat.mul_le_mul hm hn
    exact_mod_cast (show 1 < m*n by omega)
  obtain ⟨ρ,hρ,hl⟩ := fullrank_PPT_entangled_purities_tend_to_GurvitsBarnum hm hn
  exact approach_GLBound (fun _ => strictPPTEntangled.ordinary)
    (fun _ h => purity_gt_classical_ball hd h) ρ hρ hl

/-- Sharp Hilbert–Schmidt *distance*, not its square, for ordinary and strictly
positive PPT entangled states in every finite local dimension at least three.
Contains both lower bound, sharp construction, and explicit nonattainment. -/
theorem actual_PPT_entangled_HS_distance_infimum {m n : ℕ} (hm : 3≤m) (hn : 3≤n) :
    let d : ℝ := ((m*n:ℕ):ℝ)
    let r := Real.sqrt ((d*(d-1))⁻¹)
    let P := {X : Matrix (Fin m×Fin n) (Fin m×Fin n) ℂ | PPTEntangled X}
    let Q := {X : Matrix (Fin m×Fin n) (Fin m×Fin n) ℂ | strictPPTEntangled X}
    IsGLB (distToMixed '' P) r ∧ r ∉ distToMixed '' P ∧
    IsGLB (distToMixed '' Q) r ∧ r ∉ distToMixed '' Q := by
  obtain ⟨ρ,hρ,hl⟩ := fullrank_PPT_entangled_HS_distance_tends_to_GurvitsBarnum hm hn
  exact approach_GLBound (fun _ => strictPPTEntangled.ordinary)
    (fun _ h => radial_bound_nonattained hm hn h) ρ hρ (Real.continuous_sqrt.tendsto _ |>.comp hl)

#print axioms classical_separable_of_purity
#print axioms actual_PPT_entangled_purity_infimum
#print axioms actual_PPT_entangled_HS_distance_infimum
end
end PPTBoundary
