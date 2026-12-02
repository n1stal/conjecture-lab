module
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Polynomial.Roots
@[expose] public section
noncomputable section
open Set Submodule BigOperators
open scoped Polynomial
namespace DeterminantalKneser
variable {K V W : Type*} [Field K] [Infinite K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

omit [Infinite K] in
/-- A fixed line through a point outside a subspace meets it at most once. -/
theorem finite_bad (S : Submodule K V) (w v : V) (hw : w ∉ S) :
    {t : K | w + t • v ∈ S}.Finite := by
  apply Set.Subsingleton.finite
  intro a ha b hb
  change w + a • v ∈ S at ha
  change w + b • v ∈ S at hb
  by_contra h
  have hsub : (a-b) • v ∈ S := by
    convert S.sub_mem ha hb using 1
    rw [sub_smul]
    abel
  have hv : v ∈ S := by
    have H := S.smul_mem (a-b)⁻¹ hsub
    rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr h), one_smul] at H
  exact hw (by simpa using S.sub_mem ha (S.smul_mem a hv))

/-- Finite unions of proper linear subspaces do not cover an infinite-field space. -/
theorem avoid_finite (B : Finset (Submodule K V)) (hB : ∀ S ∈ B, S ≠ ⊤) :
    ∃ w : V, ∀ S ∈ B, w ∉ S := by
  classical
  induction B using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert S B hS ih =>
    obtain ⟨w, hw⟩ := ih (fun T hT => hB T (Finset.mem_insert_of_mem hT))
    by_cases hs : w ∈ S
    · obtain ⟨v, hv⟩ : ∃ v : V, v ∉ S := by
        simpa [Submodule.eq_top_iff'] using hB S (Finset.mem_insert_self S B)
      have hbad : (⋃ T ∈ B, {t : K | w + t • v ∈ T}).Finite :=
        B.finite_toSet.biUnion (fun T hT => finite_bad T w v (hw T hT))
      obtain ⟨t, ht⟩ := (hbad.union (Set.finite_singleton (0 : K))).exists_notMem
      have ht0 : t ≠ 0 := fun he => ht (Or.inr he)
      refine ⟨w + t • v, ?_⟩
      intro T hT hmem
      rcases Finset.mem_insert.mp hT with rfl | hT
      · apply hv
        have H := T.smul_mem t⁻¹ (show t • v ∈ T by simpa using T.sub_mem hmem hs)
        rwa [smul_smul, inv_mul_cancel₀ ht0, one_smul] at H
      · exact ht (Or.inl (Set.mem_iUnion₂.mpr ⟨T,hT,hmem⟩))
    · exact ⟨w, fun T hT => (Finset.mem_insert.mp hT).elim (fun h => h ▸ hs) (hw T)⟩

omit [Infinite K] in
/-- A linearly independent finite family stays independent under a generic affine
    perturbation. The exceptional set is finite. -/
theorem independent_perturb {n : ℕ} (a b : Fin n → W)
    (ha : LinearIndependent K a) :
    {t : K | ¬ LinearIndependent K (fun j => a j + t • b j)}.Finite := by
  classical
  let S := span K (range a)
  obtain ⟨p,hp⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  let f : W →ₗ[K] (Fin n →₀ K) := ha.repr.comp p
  have hf : ∀ j, f (a j) = Finsupp.single j 1 := by
    intro j
    have hj : a j ∈ S := subset_span (mem_range_self j)
    have hh : p (a j) = ⟨a j,hj⟩ := by
      exact DFunLike.congr_fun hp ⟨a j,hj⟩
    simp [f,hh,ha.repr_eq_single j ⟨a j,hj⟩ rfl]
  let M : Matrix (Fin n) (Fin n) K[X] :=
    fun i j => Polynomial.C (f (a j) i) + Polynomial.X * Polynomial.C (f (b j) i)
  have hEval : ∀ t : K, M.det.eval t =
      (Matrix.of (fun i j => f (a j + t • b j) i) : Matrix (Fin n) (Fin n) K).det := by
    intro t
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    change Polynomial.eval t (M i j) = f (a j + t • b j) i
    simp [M, smul_eq_mul]
    exact mul_comm _ _
  have hm0 : M.det.eval 0 = 1 := by
    rw [hEval]
    have he : (Matrix.of (fun i j => f (a j + (0:K) • b j) i) :
        Matrix (Fin n) (Fin n) K) = 1 := by
      ext i j
      simp [hf, Matrix.one_apply, Finsupp.single_apply, eq_comm]
    rw [he, Matrix.det_one]
  have hm : M.det ≠ 0 := by intro h; rw [h, Polynomial.eval_zero] at hm0; exact zero_ne_one hm0
  apply (M.det.finite_setOfPred_isRoot hm).subset
  intro t ht
  change ¬ LinearIndependent K (fun j => a j + t • b j) at ht
  change M.det.eval t = 0
  rw [hEval]
  by_contra hd
  apply ht
  have hi := Matrix.linearIndependent_cols_of_det_ne_zero hd
  let g : W →ₗ[K] (Fin n → K) := Finsupp.lcoeFun.comp f
  exact LinearIndependent.of_comp g hi

/-- Tangent condition for a maximal-rank pencil. -/
theorem pencil_tangent [FiniteDimensional K W]
    (A B : V →ₗ[K] W) (bad : Set K) (hbad : bad.Finite)
    (hmax : ∀ t ∉ bad, Module.finrank K (LinearMap.range (A+t • B)) ≤
          Module.finrank K (LinearMap.range A))
    {k : V} (hk : A k = 0) : B k ∈ LinearMap.range A := by
  classical
  by_contra hmem
  let d := Module.finrank K (LinearMap.range A)
  let e := Module.finBasis K (LinearMap.range A)
  have hex : ∀ j : Fin d, ∃ x : V, A x = (e j : W) := fun j => (e j).property
  choose x hx using hex
  let a : Fin (d+1) → W := Fin.snoc (fun j => A (x j)) (B k)
  let b : Fin (d+1) → W := Fin.snoc (fun j => B (x j)) 0
  have ha : LinearIndependent K a := by
    apply LinearIndependent.finSnoc
    · simp only [hx]
      exact e.linearIndependent.map' _ (LinearMap.range A).ker_subtype
    · apply fun hh => hmem ?_
      apply (span_le.mpr ?_) hh
      rintro _ ⟨j,rfl⟩
      exact LinearMap.mem_range_self A _
  have hfin := independent_perturb a b ha
  obtain ⟨t,ht⟩ := (hbad.union (hfin.union (Set.finite_singleton (0:K)))).exists_notMem
  have ht0 : t ≠ 0 := fun h => ht (Or.inr (Or.inr h))
  have hli : LinearIndependent K (fun j => a j + t • b j) := by
    by_contra h
    exact ht (Or.inr (Or.inl h))
  let R := LinearMap.range (A+t • B)
  have hr : ∀ j : Fin (d+1), a j + t • b j ∈ R := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [a,b,Fin.snoc_last,smul_zero,add_zero]
      have hh : (A+t • B) k ∈ R := LinearMap.mem_range_self _ _
      have hs := R.smul_mem t⁻¹ hh
      simpa [LinearMap.add_apply, LinearMap.smul_apply, hk, smul_smul, inv_mul_cancel₀ ht0] using hs
    · simp only [a,b,Fin.snoc_castSucc]
      exact LinearMap.mem_range_self _ _
  let z : Fin (d+1) → R := fun j => ⟨a j + t • b j,hr j⟩
  have hz : LinearIndependent K z := LinearIndependent.of_comp R.subtype hli
  have hc := hz.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hc
  have hh := hmax t (fun h => ht (Or.inl h))
  dsimp [R,d] at hc
  omega
end DeterminantalKneser
