module
public import KLRLeadingLimitBounds
public import KLRFinal

@[expose] public section
noncomputable section

namespace KLR2025
open Polynomial Finset MeasureTheory Set Filter
open scoped BigOperators Classical ENNReal Topology

/-- The actual real area values of all monic degree n polynomials with roots
in the closed unit disk, counted with multiplicity. -/
def diskAreaValues (n:ℕ) (t:ℝ) : Set ℝ :=
  {x | ∃ a:Fin n→ℂ,(∀ i,‖a i‖≤1) ∧ x=evalLemArea (rootPolynomial a) t}

def circleAreaValues (n:ℕ) (t:ℝ) : Set ℝ :=
  {x | ∃ a:Fin n→ℂ,(∀ i,‖a i‖=1) ∧ x=evalLemArea (rootPolynomial a) t}

def diskMinimumArea (n:ℕ) (t:ℝ) : ℝ := sInf (diskAreaValues n t)
def circleMinimumArea (n:ℕ) (t:ℝ) : ℝ := sInf (circleAreaValues n t)

theorem circleAreaValues_subset (n:ℕ)(t:ℝ):
    circleAreaValues n t⊆diskAreaValues n t := by
  rintro x ⟨a,ha,hx⟩
  exact ⟨a,fun i=>(ha i).le,hx⟩

theorem circleAreaValues_nonempty (n:ℕ)(t:ℝ):
    (circleAreaValues n t).Nonempty := by
  exact ⟨evalLemArea (rootPolynomial (unityRoots n)) t,unityRoots n,
    unityRoots_norm n,rfl⟩

theorem diskAreaValues_nonempty (n:ℕ)(t:ℝ):
    (diskAreaValues n t).Nonempty :=
  (circleAreaValues_nonempty n t).mono (circleAreaValues_subset n t)

theorem diskAreaValues_bddBelow (n:ℕ)(t:ℝ):
    BddBelow (diskAreaValues n t) := by
  refine ⟨0,?_⟩
  rintro x ⟨a,ha,rfl⟩
  exact ENNReal.toReal_nonneg

theorem circleAreaValues_bddBelow (n:ℕ)(t:ℝ):
    BddBelow (circleAreaValues n t) :=
  (diskAreaValues_bddBelow n t).mono (circleAreaValues_subset n t)

theorem diskMinimumArea_le_circle (n:ℕ)(t:ℝ):
    diskMinimumArea n t≤circleMinimumArea n t := by
  unfold diskMinimumArea circleMinimumArea
  exact le_csInf (circleAreaValues_nonempty n t) fun x hx =>
    csInf_le (diskAreaValues_bddBelow n t) (circleAreaValues_subset n t hx)

theorem circleMinimumArea_le_unity (n:ℕ)(t:ℝ):
    circleMinimumArea n t≤evalLemArea (rootPolynomial (unityRoots n)) t := by
  unfold circleMinimumArea
  exact csInf_le (circleAreaValues_bddBelow n t) ⟨unityRoots n,unityRoots_norm n,rfl⟩

/-- A genuine near-minimizer, using only infimum, not a presumed attained
optimum or an assumed finite set of candidate roots. -/
theorem exists_disk_approx_min (n:ℕ)(t:ℝ){ε:ℝ}(hε:0<ε):
    ∃a:Fin n→ℂ,(∀i,‖a i‖≤1) ∧
      evalLemArea (rootPolynomial a) t<diskMinimumArea n t+ε := by
  have hlt : diskMinimumArea n t < diskMinimumArea n t+ε := by linarith
  obtain ⟨x,hx,hxl⟩ := exists_lt_of_csInf_lt (diskAreaValues_nonempty n t) hlt
  obtain ⟨a,ha,he⟩ := hx
  exact ⟨a,ha,he ▸ hxl⟩

theorem diskMinimumArea_order_upper {t:ℝ}(ht:0<t)(ht1:t<1):
    ∃ B:ℝ,∀ n:ℕ,0<n→(n:ℝ)*diskMinimumArea n t≤B := by
  obtain ⟨C,hC,hU⟩ := klr_upper_subunit ht ht1
  refine ⟨C,?_⟩
  intro n hn
  obtain ⟨a,ha,hL⟩ := hU n hn
  have hM : diskMinimumArea n t≤evalLemArea (rootPolynomial a) t :=
    csInf_le (diskAreaValues_bddBelow n t) ⟨a,fun i=>(ha i).le,rfl⟩
  have hN : (0:ℝ)<n := by exact_mod_cast hn
  have h := mul_le_mul_of_nonneg_left (hM.trans hL) hN.le
  have he : (n:ℝ)*(C/(n:ℝ))=C := by field_simp [hN.ne']
  rwa [he] at h

end KLR2025
