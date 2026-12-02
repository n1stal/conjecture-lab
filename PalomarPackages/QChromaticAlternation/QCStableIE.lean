module
public import QCClassWeights
public import QCSummation
@[expose] public section
open Finset Function
namespace QC
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

def Proper {D : Type*} (uv:E→Edge V) (A:Finset E) (f:V→D) : Prop :=
  ∀ e∈A, f (uv e).1 ≠ f (uv e).2

instance {D:Type*} [DecidableEq D] (uv:E→Edge V) (A:Finset E) (f:V→D) :
    Decidable (Proper uv A f) :=
  inferInstanceAs (Decidable (∀ e∈A,f (uv e).1 ≠ f (uv e).2))
instance {D:Type*} [DecidableEq D] (uv:E→Edge V) (A:Finset E) (f:V→D) :
    Decidable (EdgeCompatible uv A f) :=
  inferInstanceAs (Decidable (∀ e∈A,f (uv e).1 = f (uv e).2))

noncomputable def edgeCompatEquiv {D : Type*} (uv : E→Edge V) (A:Finset E) :
    {c:V→D // EdgeCompatible uv A c} ≃ (PartType (edgeClass uv A)→D) :=
  (Equiv.subtypeEquivRight (fun f => (edgeClass_spec uv A f).symm)).trans
    (compatibleEquiv (edgeClass uv A))

theorem edgeCompatEquiv_symm {D : Type*} (uv : E→Edge V) (A:Finset E)
    (c : PartType (edgeClass uv A)→D) :
    ((edgeCompatEquiv uv A).symm c).val = c ∘ partOf (edgeClass uv A) := rfl

theorem signed_bad_subset {D : Type*} [DecidableEq D] (uv : E→Edge V)
    (A:Finset E) (f:V→D) (z:ℝ) :
    ∑ R∈A.powerset, (-1:ℝ)^R.card * (if EdgeCompatible uv R f then z else 0) =
      if Proper uv A f then z else 0 := by
  classical
  let B := A.filter fun e => f (uv e).1 = f (uv e).2
  have hB : B⊆A := filter_subset _ _
  have hcomp : ∀ R∈A.powerset, EdgeCompatible uv R f ↔ R⊆B := by
    intro R hR
    constructor
    · intro h r hr
      exact mem_filter.mpr ⟨(mem_powerset.mp hR) hr,h r hr⟩
    · intro h e he
      exact (mem_filter.mp (h he)).2
  calc
    _ = ∑ R∈A.powerset, if R∈B.powerset then (-1:ℝ)^R.card*z else 0 := by
      apply sum_congr rfl
      intro R hR
      by_cases h : EdgeCompatible uv R f
      · have hh := mem_powerset.mpr ((hcomp R hR).mp h)
        simp [h,hh]
      · have hh : R∉B.powerset := fun hh => h ((hcomp R hR).mpr (mem_powerset.mp hh))
        simp [h,hh]
    _ = ∑ R∈B.powerset, (-1:ℝ)^R.card*z := by
      rw [← sum_filter]
      congr 1
      ext R
      simp only [mem_filter,mem_powerset]
      exact and_iff_right_of_imp (fun h => h.trans hB)
    _ = (if B=∅ then 1 else 0)*z := by
      rw [←sum_mul]
      have h := (sum_powerset_neg_one_pow_card (x:=B))
      have hh := congrArg (fun u : ℤ => (u:ℝ)*z) h
      simpa only [Int.cast_sum,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_zero,
          Int.cast_ite] using hh
    _ = _ := by
      have he : Proper uv A f ↔ B=∅ := by
        simp [Proper,B,filter_eq_empty_iff]
      by_cases h : B=∅
      · simp [h,he.mpr h]
      · have hh : ¬ Proper uv A f := fun hh=>h (he.mp hh)
        simp [h,hh]

theorem compatible_tsum (q:ℝ) (hq:0<q) (hql:q<1) (w:V→ℕ) (hw:∀v,0<w v)
    (uv:E→Edge V) (A:Finset E) :
    ∑' f:V→ℕ,(if EdgeCompatible uv A f then q^(weightSum w f) else 0) =
      ∏ a:PartType (edgeClass uv A), (1-q^(classWeight w (edgeClass uv A) a))⁻¹ := by
  classical
  have hs : (∑' f:V→ℕ,(if EdgeCompatible uv A f then q^(weightSum w f) else 0)) =
      ∑' f:{f:V→ℕ // EdgeCompatible uv A f}, q^(weightSum w f.val) := by
    calc
      _ = ∑' f:V→ℕ, ({f:V→ℕ | EdgeCompatible uv A f} : Set (V→ℕ)).indicator
          (fun f=>q^(weightSum w f)) f := by
        apply tsum_congr
        intro f
        by_cases h:EdgeCompatible uv A f <;> simp [Set.indicator,h]
      _ = _ := (_root_.tsum_subtype {f:V→ℕ | EdgeCompatible uv A f}
          (fun f=>q^(weightSum w f))).symm

  rw [hs]
  let e : {c:V→ℕ // EdgeCompatible uv A c} ≃ (PartType (edgeClass uv A)→ℕ) :=
    edgeCompatEquiv uv A
  rw [← e.symm.tsum_eq]
  have h := (geometric_all q hq hql (classWeight w (edgeClass uv A))
    (classWeight_pos w hw (edgeClass uv A))).tsum_eq
  rw [←h]
  apply tsum_congr
  intro c
  congr 1
  change weightSum w (c ∘ partOf (edgeClass uv A)) = _
  exact sum_mul_classWeight w (edgeClass uv A) c

noncomputable def stableIE (q:ℝ) (w:V→ℕ) (uv:E→Edge V) (A:Finset E) : ℝ :=
  ∑ R∈A.powerset, (-1:ℝ)^R.card *
    ∏ a:PartType (edgeClass uv R), (1-q^(classWeight w (edgeClass uv R) a))⁻¹

theorem stableIE_tsum (q:ℝ) (hq:0<q) (hql:q<1) (w:V→ℕ) (hw:∀v,0<w v)
    (uv:E→Edge V) (A:Finset E) :
    stableIE q w uv A = ∑' f:V→ℕ, if Proper uv A f then q^(weightSum w f) else 0 := by
  classical
  unfold stableIE
  simp_rw [←compatible_tsum q hq hql w hw uv, ← tsum_mul_left]
  have hs := (geometric_all q hq hql w hw).summable
  have hR : ∀ R∈A.powerset,
      Summable (fun f:V→ℕ => (-1:ℝ)^R.card * (if EdgeCompatible uv R f then q^(weightSum w f) else 0)) := by
    intro R _
    apply Summable.mul_left
    refine hs.of_nonneg_of_le (fun f => ?_) (fun f => ?_)
    · split <;> positivity
    · split
      · exact le_rfl
      · positivity
  rw [← Summable.tsum_finsetSum hR]
  apply tsum_congr
  intro f
  exact signed_bad_subset uv A f _
end QC
