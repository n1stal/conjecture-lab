module
public import CoordinateRepBridge
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
@[expose] public section
noncomputable section
open Set Submodule BigOperators Module LinearMap
namespace DeterminantalKneser
set_option linter.unusedSectionVars false
variable {K E W : Type*} [Field K] [Fintype E] [DecidableEq E]
variable [AddCommGroup W] [Module K W]

def extendCoeff (X:Set E) (c:X→K) : E→K := by
  classical
  exact fun e=>if he:e∈X then c ⟨e,he⟩ else 0

@[simp] theorem extendCoeff_mem (X:Set E) (c:X→K) {e:E} (he:e∈X) :
    extendCoeff X c e=c ⟨e,he⟩ := by simp [extendCoeff,he]

@[simp] theorem extendCoeff_notMem (X:Set E) (c:X→K) {e:E} (he:e∉X) :
    extendCoeff X c e=0 := by simp [extendCoeff,he]

theorem linearCombination_extend (v:E→W) (X:Set E) (c:X→K) :
    Fintype.linearCombination K v (extendCoeff X c) =
      letI : Fintype X := Fintype.ofFinite X
      Fintype.linearCombination K (fun x:X=>v x) c := by
  classical
  let : Fintype X := Fintype.ofFinite X
  rw [Fintype.linearCombination_apply]
  change (∑ e:E,extendCoeff X c e • v e)=_
  rw [Fintype.linearCombination_apply]
  have h : (∑ e∈X.toFinset,extendCoeff X c e • v e) =
      ∑ x:X,c x • v x := by
    rw [Finset.sum_subtype (p:=fun e:E=>e∈X) X.toFinset (fun e=>by simp)]
    apply Finset.sum_congr rfl
    intro e _
    simp [e.property]
  rw [←h]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro e _ he
  have hne:e∉X := by simpa using he
  simp [hne]

theorem linComb_mem_span_support (v:E→W) (X:Set E) (a:E→K)
    (ha:∀e∉X,a e=0) :
    Fintype.linearCombination K v a ∈ span K (v '' X) := by
  rw [Fintype.linearCombination_apply]
  apply Submodule.sum_mem
  intro e _
  by_cases he:e∈X
  · exact smul_mem _ _ (subset_span ⟨e,he,rfl⟩)
  · rw [ha e he,zero_smul]
    exact zero_mem _

theorem exists_supported_coeff (v:E→W) (X:Set E) {y:W}
    (hy:y∈span K (v '' X)) :
    ∃ a:E→K,(∀e∉X,a e=0) ∧ Fintype.linearCombination K v a=y := by
  classical
  let : Fintype X:=Fintype.ofFinite X
  have hspan : range (fun x:X=>v x)=v '' X := by aesop
  rw [←hspan,←Fintype.range_linearCombination] at hy
  obtain ⟨c,hc⟩:=hy
  exact ⟨extendCoeff X c,fun e he=>extendCoeff_notMem X c he,
    (linearCombination_extend v X c).trans hc⟩

def coeffKernel (v:E→W) : Submodule K (E→K) :=
  LinearMap.ker (Fintype.linearCombination K v)

def kernelProjection (v:E→W) (X:Set E) : coeffKernel (K:=K) v →ₗ[K] (X→K) :=
  LinearMap.pi (fun x:X => (LinearMap.proj (R:=K) (φ:=fun _ : E=>K) x.val).comp
    (coeffKernel (K:=K) v).subtype)

@[simp] theorem kernelProjection_apply (v:E→W) (X:Set E) (a:coeffKernel (K:=K) v) (x:X) :
    kernelProjection (K:=K) v X a x=a.val x.val := rfl

theorem kernelProjection_surj_iff (v:E→W) (hv:span K (range v)=⊤) (X:Set E) :
    Function.Surjective (kernelProjection (K:=K) v X) ↔ span K (v '' Xᶜ)=⊤ := by
  classical
  let L:=Fintype.linearCombination K v
  constructor
  · intro hsurj
    apply eq_top_iff.mpr
    intro y _
    have hy : y∈ LinearMap.range L := by rw [Fintype.range_linearCombination,hv]; exact mem_top
    obtain ⟨a,ha⟩:=hy
    obtain ⟨k,hk⟩:=hsurj (fun x:X=>a x.val)
    have hkzero : L k.val=0 := k.property
    have hsupp : ∀ e∉Xᶜ,(a-k.val) e=0 := by
      intro e he
      have heX:e∈X := by simpa using he
      have hh := congrFun hk ⟨e,heX⟩
      change k.val e=a e at hh
      simp [Pi.sub_apply,hh]
    have hh:=linComb_mem_span_support v Xᶜ (a-k.val) hsupp
    change L (a-k.val)∈_ at hh
    rw [map_sub,ha,hkzero,sub_zero] at hh
    exact hh
  · intro hspan c
    let a:=extendCoeff X c
    have hy : -L a∈span K (v '' Xᶜ) := by rw [hspan];exact mem_top
    obtain ⟨b,hb,hL⟩:=exists_supported_coeff v Xᶜ hy
    have hz : L (a+b)=0 := by rw [map_add,hL,add_neg_cancel]
    refine ⟨⟨a+b,hz⟩,?_⟩
    funext x
    change (a+b) x.val=c x
    have hx : x.val∉Xᶜ := by simp
    simp [a,Pi.add_apply,x.property,hb _ hx]

end DeterminantalKneser
