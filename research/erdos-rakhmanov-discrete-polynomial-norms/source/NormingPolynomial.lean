module
public import NormingBase
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section
noncomputable section
namespace ErdosDiscreteNorm
open Polynomial Finset Set Function
open scoped BigOperators Matrix

/-- The native polynomial evaluation linear map at an arbitrary family of sites. -/
def polyEvalLinear {α : Type*} (z : α → ℂ) : Polynomial ℂ →ₗ[ℂ] (α → ℂ) where
  toFun P i := P.eval (z i)
  map_add' P Q := by
    funext i
    exact Polynomial.eval_add
  map_smul' c P := by
    funext i
    change (c • P).eval (z i) = c * P.eval (z i)
    rw [Polynomial.smul_eq_C_mul,Polynomial.eval_mul,Polynomial.eval_C]

def sampleLinear {N : ℕ} (g : ModeKind) (nodes : Fin N → ℝ) :
    Polynomial ℂ →ₗ[ℂ] (Fin N → ℂ) :=
  polyEvalLinear (fun i => point g (nodes i))

def ambientLinear {N M : ℕ} (g : ModeKind) (nodes : Fin N → ℝ) :
    Polynomial ℂ →ₗ[ℂ] (Ambient N M → ℂ) :=
  polyEvalLinear (fun y => point g (angles (M:=M) nodes y))

@[simp] theorem sampleLinear_apply {N : ℕ} (g : ModeKind) (nodes : Fin N → ℝ)
    (P : Polynomial ℂ) : sampleLinear g nodes P = sampleVec g nodes P := rfl

@[simp] theorem ambientLinear_apply {N M : ℕ} (g : ModeKind) (nodes : Fin N → ℝ)
    (P : Polynomial ℂ) : ambientLinear (M:=M) g nodes P = ambientVec g nodes P := rfl

@[simp] theorem ambientVec_inl {N M : ℕ} (g : ModeKind) (nodes : Fin N → ℝ)
    (P : Polynomial ℂ) (i : Fin N) :
    ambientVec (M:=M) g nodes P (Sum.inl i) = sampleVec g nodes P i := rfl

instance degreeLTFiniteDimensional (n : ℕ) :
    FiniteDimensional ℂ (Polynomial.degreeLT ℂ n) :=
  (Polynomial.degreeLTEquiv ℂ n).symm.finiteDimensional

theorem degreeLT_finrank_eq (D : ℕ) :
    Module.finrank ℂ (Polynomial.degreeLT ℂ (D+1)) = D+1 := by
  rw [(Polynomial.degreeLTEquiv ℂ (D+1)).finrank_eq]
  simp

theorem submodule_finite_of_le_degreeLT {D : ℕ} {X : Submodule ℂ (Polynomial ℂ)}
    (hXD : X ≤ Polynomial.degreeLT ℂ (D+1)) : FiniteDimensional ℂ X :=
  FiniteDimensional.of_injective (Submodule.inclusion hXD) (Submodule.inclusion_injective hXD)

/-- Each native mode is genuinely the evaluation of a polynomial. -/
def modePoly (g : ModeKind) (k : ℕ) : Polynomial ℂ :=
  match g with
  | .interval => Polynomial.Chebyshev.T ℂ (k:ℤ)
  | .circle => Polynomial.X^k

theorem modePoly_eval (g : ModeKind) (k : ℕ) (t : ℝ) :
    (modePoly g k).eval (point g t) = mode g k t := by
  cases g
  · simp only [modePoly,point,mode,Nat.cast_one,one_mul]
    rw [← Polynomial.Chebyshev.complex_ofReal_eval_T]
    exact_mod_cast (Polynomial.Chebyshev.T_real_cos t (k:ℤ))
  · simp only [modePoly,point,mode,Polynomial.eval_pow,Polynomial.eval_X]
    unfold wave
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring

theorem modePoly_mem_degreeLT (g : ModeKind) {k D : ℕ} (hk : k ≤ D) :
    modePoly g k ∈ Polynomial.degreeLT ℂ (D+1) := by
  apply Polynomial.mem_degreeLT.mpr
  cases g
  · simp only [modePoly,Polynomial.Chebyshev.degree_T,Int.natAbs_natCast]
    exact_mod_cast (show k < D+1 by omega)
  · simp only [modePoly,Polynomial.degree_X_pow]
    exact_mod_cast (show k < D+1 by omega)

theorem modeVec_mem_low {N M D k : ℕ} (g : ModeKind) (nodes : Fin N → ℝ)
    (hk : k ≤ D) :
    modeVec (M:=M) g nodes k ∈
      (Polynomial.degreeLT ℂ (D+1)).map (ambientLinear (M:=M) g nodes) := by
  apply Submodule.mem_map.mpr
  refine ⟨modePoly g k,modePoly_mem_degreeLT g hk,?_⟩
  funext y
  exact modePoly_eval g k (angles (M:=M) nodes y)

theorem low_finrank_le {N M D : ℕ} (g : ModeKind) (nodes : Fin N → ℝ) :
    Module.finrank ℂ ((Polynomial.degreeLT ℂ (D+1)).map
      (ambientLinear (M:=M) g nodes)) ≤ D+1 := by
  simpa only [degreeLT_finrank_eq] using
    Submodule.finrank_map_le (ambientLinear (M:=M) g nodes) (Polynomial.degreeLT ℂ (D+1))

theorem sample_map_finrank {N : ℕ} (g : ModeKind) (nodes : Fin N → ℝ)
    (X : Submodule ℂ (Polynomial ℂ))
    (hinj : Function.Injective (fun P : X => sampleVec g nodes P)) :
    Module.finrank ℂ (X.map (sampleLinear g nodes)) = Module.finrank ℂ X := by
  rw [← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj hinj

theorem ambient_map_finrank {N M : ℕ} (g : ModeKind) (nodes : Fin N → ℝ)
    (X : Submodule ℂ (Polynomial ℂ))
    (hinj : Function.Injective (fun P : X => sampleVec g nodes P)) :
    Module.finrank ℂ (X.map (ambientLinear (M:=M) g nodes)) = Module.finrank ℂ X := by
  rw [← LinearMap.range_domRestrict]
  apply LinearMap.finrank_range_of_inj
  intro P Q he
  apply hinj
  funext i
  exact congrFun he (Sum.inl i)

/-- Native root counting: polynomial evaluation on distinct sites is
injective for every subspace of the indicated degree when N>D. -/
theorem sample_injective_of_distinct {N D : ℕ} (g : ModeKind) (nodes : Fin N → ℝ)
    (X : Submodule ℂ (Polynomial ℂ)) (hXD : X ≤ Polynomial.degreeLT ℂ (D+1))
    (hND : D < N) (hnode : Function.Injective (fun i => point g (nodes i))) :
    Function.Injective (fun P : X => sampleVec g nodes P) := by
  classical
  intro P Q he
  apply Subtype.ext
  by_contra hp
  let R : Polynomial ℂ := (P : Polynomial ℂ)-(Q : Polynomial ℂ)
  have hR : R ≠ 0 := sub_ne_zero.mpr hp
  have hRL : R ∈ Polynomial.degreeLT ℂ (D+1) :=
    (Polynomial.degreeLT ℂ (D+1)).sub_mem (hXD P.property) (hXD Q.property)
  have hd : R.natDegree ≤ D := by
    have hlt := Polynomial.mem_degreeLT.mp hRL
    rw [Polynomial.degree_eq_natDegree hR] at hlt
    have hh : R.natDegree < D+1 := by exact_mod_cast hlt
    omega
  let Z := (Finset.univ : Finset (Fin N)).image (fun i => point g (nodes i))
  have hZ : Z.card=N := by
    dsimp only [Z]
    rw [Finset.card_image_of_injective _ hnode,Finset.card_univ,Fintype.card_fin]
  have hroot : Z.val ⊆ R.roots := by
    intro z hz
    change z ∈ Z at hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    apply (Polynomial.mem_roots hR).mpr
    change (↑P - ↑Q : Polynomial ℂ).eval (point g (nodes i)) = 0
    rw [Polynomial.eval_sub]
    exact sub_eq_zero.mpr (congrFun he i)
  have hc : Z.card ≤ R.natDegree :=
    Polynomial.card_le_degree_of_subset_roots hroot
  rw [hZ] at hc
  omega

@[simp] theorem point_interval (t : ℝ) :
    point .interval t = (Real.cos t : ℂ) := by simp [point,mode]

@[simp] theorem point_circle (t : ℝ) :
    point .circle t = Complex.exp ((t:ℂ)*Complex.I) := by simp [point,mode,wave]

theorem point_interval_surjective {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    point .interval (Real.arccos x) = (x:ℂ) := by
  rw [point_interval,Real.cos_arccos hx.1 hx.2]

theorem point_circle_surjective {z : ℂ} (hz : ‖z‖=1) :
    point .circle z.arg = z := by
  rw [point_circle]
  simpa only [hz,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I z

end ErdosDiscreteNorm
