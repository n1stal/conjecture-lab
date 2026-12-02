module
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Rank
@[expose] public section
namespace GammaDelta
open Matrix Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

variable {K E : Type*} [hK:Field K] [hFE:Fintype E] [hDE:DecidableEq E]

def principal (A:Matrix E E K) (S:Finset E) : Matrix S S K :=
  A.submatrix Subtype.val Subtype.val

def supports (x:E→K) (S:Finset E) : Prop := ∀ i, i∉S→x i=0

/-- The principal minor is singular iff there is a nonzero kernel vector
on its support, extended by zero to all coordinates. -/
theorem principal_singular_iff (A:Matrix E E K) (S:Finset E) :
    (principal A S).det=0 ↔ ∃x:E→K,x≠0∧supports x S∧∀i∈S,(A*ᵥx) i=0 := by
  classical
  have hunit : Function.Injective (principal A S).mulVec ↔ (principal A S).det≠0 :=
    by rw [Matrix.mulVec_injective_iff_isUnit,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  constructor
  · intro hdet
    have hn : ¬Function.Injective (principal A S).mulVec := fun hi=>(hunit.mp hi) hdet
    obtain ⟨u,v,huv,hne⟩:=Function.not_injective_iff.mp hn
    let y:S→K := u-v
    have hy : y≠0 := sub_ne_zero.mpr hne
    have hy0 : principal A S *ᵥ y=0 := by
      rw [show y=u-v by rfl,Matrix.mulVec_sub,huv,sub_self]
    let x : E→K := fun i=>if hi:i∈S then y ⟨i,hi⟩ else 0
    have hx : x≠0 := by
      intro h
      apply hy
      funext i
      have h' := congrFun h i.val
      simpa [x,i.property] using h'
    refine ⟨x,hx,?_,?_⟩
    · intro i hi; simp [x,hi]
    · intro i hi
      have he := congrFun hy0 ⟨i,hi⟩
      change (∑ j:S,A i j.val*y j)=0 at he
      change (∑ j:E,A i j*x j)=0
      rw [← sum_filter_add_sum_filter_not (s:=univ) (p:=fun j:E=>j∈S)]
      have hfilter1 : univ.filter (fun j:E=>j∈S)=S := by ext j;simp
      rw [hfilter1]
      have hzero : ∑ j∈univ.filter (fun j:E=>j∉S), A i j*x j=0 := by
        apply Finset.sum_eq_zero
        intro j hj
        simp [x,(mem_filter.mp hj).2]
      rw [hzero,add_zero]
      rw [← Finset.sum_coe_sort]
      simpa [x] using he
  · rintro ⟨x,hx,hs,hker⟩
    by_contra hd
    have hinj := hunit.mpr hd
    let y:S→K := fun i=>x i
    have hy : principal A S *ᵥ y=0 := by
      funext i
      change (∑ j:S,A i.val j.val*x j.val)=0
      have hsum : (∑ j:S,A i.val j.val*x j.val) = ∑ j∈S,A i.val j*x j := Finset.sum_coe_sort S (fun j=>A i.val j*x j)
      rw [hsum]
      have he := hker i i.property
      change (∑ j:E,A i.val j*x j)=0 at he
      rw [← sum_filter_add_sum_filter_not (s:=univ) (p:=fun j:E=>j∈S)] at he
      have hfilter1 : univ.filter (fun j:E=>j∈S)=S := by ext j;simp
      rw [hfilter1] at he
      have hzero : ∑ j∈univ.filter (fun j:E=>j∉S), A i.val j*x j=0 := by
        apply Finset.sum_eq_zero
        intro j hj
        simp [hs j (mem_filter.mp hj).2]
      simpa [hzero] using he
    have hy0 : y=0 := hinj (hy.trans (Matrix.mulVec_zero _).symm)
    apply hx
    funext i
    by_cases hi:i∈S
    · exact congrFun hy0 ⟨i,hi⟩
    · exact hs i hi

theorem principal_det_injective_submatrix {I:Type*} [Fintype I][DecidableEq I]
    (A:Matrix E E K) (f:I→E) (hf:Function.Injective f) :
    ∃S:Finset E,S.card=Fintype.card I ∧ (A.submatrix f f).det=(principal A S).det := by
  classical
  let S:=univ.image f
  let e:I≃S:=Equiv.ofBijective (fun i=>⟨f i,mem_image_of_mem f (mem_univ i)⟩)
    ⟨fun i j h=>hf (congrArg Subtype.val h),fun s=>by
      obtain ⟨i,_,hi⟩:=mem_image.mp s.property
      exact ⟨i,Subtype.ext hi⟩⟩
  refine ⟨S,?_,?_⟩
  · exact (Fintype.card_coe S).symm.trans (Fintype.card_congr e).symm
  · rw [← Matrix.det_submatrix_equiv_self e (principal A S)]
    rfl

theorem principal_nonzero_iff (A:Matrix E E K) (S:Finset E) :
    (principal A S).det≠0 ↔ ∀x:E→K,supports x S→(∀i∈S,(A*ᵥx) i=0)→x=0 := by
  constructor
  · intro hd x hs hk
    by_contra hn
    exact hd ((principal_singular_iff A S).mpr ⟨x,hn,hs,hk⟩)
  · intro h hd
    obtain ⟨x,hx,hs,hk⟩ := (principal_singular_iff A S).mp hd
    exact hx (h x hs hk)

#print axioms principal_singular_iff
end
end GammaDelta
