module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
@[expose] public section

noncomputable section
open scoped BigOperators
namespace HybridGPT

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 2000000

abbrev Vec (ι : Type*) := ι → ℝ

def tensor {ι κ : Type*} (a : Vec ι) (b : Vec κ) : Vec (ι × κ) :=
  fun ij => a ij.1 * b ij.2

def tensorL {ι κ : Type*} (a : Vec ι) : Vec κ →ₗ[ℝ] Vec (ι × κ) where
  toFun := tensor a
  map_add' x y := by ext ⟨i,j⟩; simp [tensor, mul_add]
  map_smul' r x := by ext ⟨i,j⟩; simp [tensor]; ring

def tensorR {ι κ : Type*} (b : Vec κ) : Vec ι →ₗ[ℝ] Vec (ι × κ) where
  toFun := fun a => tensor a b
  map_add' x y := by ext ⟨i,j⟩; simp [tensor, add_mul]
  map_smul' r x := by ext ⟨i,j⟩; simp [tensor]; ring

def dotL {ι : Type*} [Fintype ι] (a : Vec ι) : Vec ι →ₗ[ℝ] ℝ where
  toFun := fun b => ∑ i, a i * b i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi; ring

@[simp] theorem dotL_apply {ι : Type*} [Fintype ι] (a b : Vec ι) :
    dotL a b = ∑ i, a i*b i := rfl

def singleL {ι : Type*} (i : ι) : Vec ι →ₗ[ℝ] ℝ where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem singleL_apply {ι : Type*} (i : ι) (x : Vec ι) : singleL i x=x i := rfl

/-- Every real linear functional is a coefficient functional on the full coordinate space. -/
theorem linear_eq_dot {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Vec ι →ₗ[ℝ] ℝ) :
    f=dotL (fun i => f (Pi.single i 1)) := by
  apply LinearMap.ext
  intro x
  have h : x = ∑ i, x i • Pi.single i (1:ℝ) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b hb hbj
      simp [Pi.single_eq_of_ne hbj.symm]
    · simp
  conv_lhs => rw [h]
  simp only [map_sum, map_smul, dotL_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem hull_map {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (f : V →ₗ[ℝ] W) {s : Set V} {t : Set W}
    (h : ∀ x∈s, f x∈convexHull ℝ t) :
    ∀ x∈convexHull ℝ s, f x∈convexHull ℝ t := by
  intro x hx
  have hc : f '' (convexHull ℝ s) = convexHull ℝ (f '' s) := f.image_convexHull s
  have hm : f x ∈ f '' convexHull ℝ s := ⟨x,hx,rfl⟩
  rw [hc] at hm
  apply convexHull_min _ (convex_convexHull ℝ t) hm
  rintro _ ⟨y,hy,rfl⟩
  exact h y hy

theorem hull_linear_bounds {ι : Type*} (s : Set (Vec ι)) (f : Vec ι →ₗ[ℝ] ℝ)
    (a b : ℝ) (h : ∀ x ∈ s, a ≤ f x ∧ f x ≤ b) :
    ∀ x ∈ convexHull ℝ s, a ≤ f x ∧ f x ≤ b := by
  intro x hx
  have hm : f x∈f '' convexHull ℝ s := ⟨x,hx,rfl⟩
  rw [f.image_convexHull] at hm
  exact convexHull_min (by rintro _ ⟨y,hy,rfl⟩; exact h y hy)
    (convex_Icc a b) hm

theorem hull_linear_strict {ι : Type*} (s : Set (Vec ι)) (f : Vec ι →ₗ[ℝ] ℝ)
    (b : ℝ) (h : ∀ x∈s, f x < b) : ∀ x∈convexHull ℝ s, f x<b := by
  intro x hx
  have hm : f x∈f '' convexHull ℝ s := ⟨x,hx,rfl⟩
  rw [f.image_convexHull] at hm
  exact convexHull_min (by rintro _ ⟨y,hy,rfl⟩; exact h y hy) (convex_Iio b) hm

/-- Exposing a unique generator proves its extremality in the actual convex hull. -/
theorem extreme_of_expose {ι : Type*} (s : Set (Vec ι)) {x : Vec ι}
    (hx : x∈s) (f : Vec ι →ₗ[ℝ] ℝ) (hle : ∀ y∈s, f y≤f x)
    (heq : ∀ y∈s, f y=f x → y=x) :
    x∈(convexHull ℝ s).extremePoints ℝ := by
  rw [(convex_convexHull ℝ s).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff]
  refine ⟨subset_convexHull ℝ s hx, ?_⟩
  intro hx'
  have hs' : convexHull ℝ s \ {x} ⊆ {y | f y < f x} := by
    intro y hy
    have hfy : f y≤f x := by
      have hm : f y∈f '' convexHull ℝ s := ⟨y,hy.1,rfl⟩
      rw [f.image_convexHull] at hm
      exact convexHull_min (by rintro _ ⟨z,hz,rfl⟩; exact hle z hz) (convex_Iic _) hm
    change f y < f x
    by_contra! hn
    have hfyeq := le_antisymm hfy hn
    obtain ⟨k,inst,w,z,hw,hsum,hz,hcomb⟩ := (mem_convexHull_iff_exists_fintype.mp hy.1)
    have hsumf : ∑ i, w i * (f x-f (z i)) = 0 := by
      have hfy' := congrArg f hcomb
      simp only [map_sum, map_smul, smul_eq_mul] at hfy'
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, hfy', hfyeq, sub_self]
    have hz0 : ∀ i, w i * (f x-f (z i))=0 := by
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hw j)
        (sub_nonneg.mpr (hle _ (hz j))))).mp hsumf i (Finset.mem_univ i)
    have hz' : ∀ i, w i • z i = w i • x := by
      intro i
      rcases eq_or_lt_of_le (hw i) with hzero|hpos
      · rw [← hzero, zero_smul, zero_smul]
      · have hfi : f (z i)=f x := by
          have hh := (mul_eq_zero.mp (hz0 i)).resolve_left (ne_of_gt hpos)
          linarith
        rw [heq _ (hz i) hfi]
    have hyx : y=x := by
      calc
        y = ∑ i, w i • z i := hcomb.symm
        _ = ∑ i, w i • x := Finset.sum_congr rfl fun i _ => hz' i
        _ = x := by rw [← Finset.sum_smul, hsum, one_smul]
    exact hy.2 (Set.mem_singleton_iff.mpr hyx)
  have hxlt := hull_linear_strict _ f _ (fun y hy => hs' hy) _ hx'
  exact (lt_irrefl _ hxlt)

theorem span_eq_top_of_singles {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℝ (Vec ι)) (h : ∀ i, Pi.single i (1:ℝ)∈S) : S=⊤ := by
  apply top_unique
  intro x hx
  have hx' : x = ∑ i, x i • Pi.single i (1:ℝ) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b hb hbj
      simp [Pi.single_eq_of_ne hbj.symm]
    · simp
  rw [hx']
  exact S.sum_mem fun i _ => S.smul_mem _ (h i)

def products {ι κ : Type*} (s : Set (Vec ι)) (t : Set (Vec κ)) : Set (Vec (ι × κ)) :=
  {x | ∃ a∈s, ∃ b∈t, x=tensor a b}

theorem span_products {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {s : Set (Vec ι)} {t : Set (Vec κ)}
    (hs : Submodule.span ℝ s=⊤) (ht : Submodule.span ℝ t=⊤) :
    Submodule.span ℝ (products s t)=⊤ := by
  let S := Submodule.span ℝ (products s t)
  have hsall (a : Vec ι) (ha : a∈s) (b : Vec κ) : tensor a b∈S := by
    have hh : t ⊆ S.comap (tensorL a) := by
      intro z hz
      exact Submodule.subset_span ⟨a,ha,z,hz,rfl⟩
    have hh' : Submodule.span ℝ t ≤ S.comap (tensorL a) := Submodule.span_le.mpr hh
    rw [ht] at hh'
    exact hh' (by trivial : b∈(⊤ : Submodule ℝ (Vec κ)))
  have hall (a : Vec ι) (b : Vec κ) : tensor a b∈S := by
    have hh : s ⊆ S.comap (tensorR b) := fun z hz => hsall z hz b
    have hh' : Submodule.span ℝ s ≤ S.comap (tensorR b) := Submodule.span_le.mpr hh
    rw [hs] at hh'
    exact hh' (by trivial : a∈(⊤ : Submodule ℝ (Vec ι)))
  apply span_eq_top_of_singles
  intro ⟨i,j⟩
  have hh := hall (Pi.single i (1:ℝ)) (Pi.single j (1:ℝ))
  convert hh using 1
  ext ⟨k,l⟩
  by_cases hi : k=i <;> by_cases hj : l=j <;> simp [tensor,Pi.single,hi,hj,Prod.mk.injEq]

/-- Product states of mixtures are genuine mixtures of product generators. -/
theorem tensor_hull {ι κ : Type*} {s : Set (Vec ι)} {t : Set (Vec κ)}
    {a : Vec ι} {b : Vec κ} (ha : a∈convexHull ℝ s) (hb : b∈convexHull ℝ t) :
    tensor a b∈convexHull ℝ (products s t) := by
  apply hull_map (tensorR b) (s:=s) (t:=products s t) _ a ha
  intro x hx
  exact hull_map (tensorL x) (s:=t) (t:=products s t)
    (fun y hy => subset_convexHull ℝ _ ⟨x,hx,y,hy,rfl⟩) b hb

#print axioms extreme_of_expose
#print axioms span_products
end HybridGPT
