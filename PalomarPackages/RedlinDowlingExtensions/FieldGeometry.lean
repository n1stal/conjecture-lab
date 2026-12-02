module
public import Exponent
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
@[expose] public section
namespace DowlingExtensions
open Finset Submodule Module
noncomputable section
variable {K : Type*} [kField : Field K]
abbrev KV (K : Type*) (n : ℕ) := Fin n → K
def ksupp {n : ℕ} (x : KV K n) : Finset (Fin n) := by
  classical
  exact univ.filter (fun i=>x i≠0)
@[simp] theorem mem_ksupp {n} (x:KV K n) (i:Fin n) : i∈ksupp x ↔ x i≠0 := by simp [ksupp]
def knormal {n : ℕ} (f : KV K n) : KV K n →ₗ[K] K :=
  { toFun := fun x => ∑ i, f i*x i
    map_add' := by intro x y; simp [mul_add,sum_add_distrib]
    map_smul' := by intro c x; simp [mul_left_comm,←mul_sum] }
def ksparse {n : ℕ} (U : Submodule K (KV K n)) : Submodule K (KV K n) :=
  span K {x : KV K n | (ksupp x).card ≤ 2 ∧ x ∈ U}
theorem ksparse_le {n : ℕ} (U : Submodule K (KV K n)) : ksparse U≤U := by
  apply span_le.mpr
  intro x hx
  exact hx.2
theorem ksparse_mem {n : ℕ} {U : Submodule K (KV K n)} {x : KV K n}
    (hc : (ksupp x).card≤2) (hm:x∈U) : x∈ksparse U :=
  subset_span ⟨hc,hm⟩
theorem knormal_single {n : ℕ} (f : KV K n) (i:Fin n) (a:K) :
    knormal f (Pi.single i a) = f i*a := by
  unfold knormal
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  rw [sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · simp
theorem knormal_ne_zero {n : ℕ} {f : KV K n} (hf:f≠0) : knormal f≠0 := by
  intro h
  apply hf
  funext i
  have he := DFunLike.congr_fun h (Pi.single i (1:K))
  rwa [knormal_single,mul_one,LinearMap.zero_apply] at he
theorem knormal_surj {n : ℕ} {f : KV K n} (hf:f≠0) : Function.Surjective (knormal f) := by
  have hi : ∃ i,f i≠0 := by
    by_contra h
    push Not at h
    exact hf (funext h)
  obtain ⟨i,hi⟩ := hi
  intro a
  refine ⟨Pi.single i (a/f i),?_⟩
  rw [knormal_single,mul_div_assoc',mul_comm (f i) a,mul_div_cancel_right₀ _ hi]
theorem knormal_ker_finrank {n : ℕ} {f : KV K n} (hf:f≠0) :
    finrank K (knormal f).ker+1=n := by
  have h := LinearMap.finrank_range_add_finrank_ker (knormal f)
  rw [LinearMap.range_eq_top.mpr (knormal_surj hf),finrank_top,Module.finrank_self,
    Module.finrank_pi_fintype] at h
  simp at h
  omega
theorem ksparse_adjust {n : ℕ} (i j:Fin n) (a:K) :
    (ksupp (Pi.single i (1:K)-a•Pi.single j (1:K))).card≤2 := by
  have hs : ksupp (Pi.single i (1:K)-a•Pi.single j (1:K)) ⊆ {i,j} := by
    intro k hk
    by_contra hn
    have hki : k≠i := fun h=>hn (by simp [h])
    have hkj : k≠j := fun h=>hn (by simp [h])
    exact (mem_ksupp _ _).mp hk (by simp [Pi.single_eq_of_ne hki,Pi.single_eq_of_ne hkj])
  exact (card_le_card hs).trans (card_insert_le _ _ |>.trans (by simp))
theorem coordinate_expand {n : ℕ} (x : KV K n) : (∑ i,x i•Pi.single i (1:K))=x := by
  funext j
  rw [Finset.sum_apply,sum_eq_single j]
  · simp
  · intro i _ hi; simp [Pi.single_eq_of_ne hi.symm]
  · simp
theorem knormal_ker_spanned {n : ℕ} {f : KV K n} (hf:f≠0) :
    ksparse (knormal f).ker=(knormal f).ker := by
  classical
  apply le_antisymm (ksparse_le _)
  intro x hx
  have h : knormal f x=0 := hx
  obtain ⟨j,hj⟩ : ∃j,f j≠0 := by
    by_contra hh; push Not at hh; exact hf (funext hh)
  let a : Fin n→KV K n := fun i => Pi.single i (1:K) - (f i/f j)•Pi.single j (1:K)
  have ha : ∀ i,a i∈ksparse (knormal f).ker := by
    intro i
    apply ksparse_mem (ksparse_adjust i j _)
    change knormal f (a i)=0
    dsimp [a]
    rw [map_sub,map_smul,knormal_single,knormal_single,mul_one,mul_one]
    change f i-(f i/f j)*f j=0
    rw [div_mul_cancel₀ _ hj,sub_self]
  have he : (∑ i,x i•a i)=x := by
    unfold a
    simp_rw [smul_sub,smul_smul,sum_sub_distrib,coordinate_expand,←sum_smul]
    have hc : (∑ i,x i*(f i/f j))=0 := by
      have hs : ∀ i:Fin n,x i*(f i/f j)=(f i*x i)*(f j)⁻¹ := by intro i; rw [div_eq_mul_inv]; ring
      simp_rw [hs,←sum_mul]
      change knormal f x*(f j)⁻¹=0
      rw [h,zero_mul]
    rw [hc,zero_smul,sub_zero]
  rw [←he]
  exact sum_mem fun i _=>smul_mem _ _ (ha i)
end
end DowlingExtensions
