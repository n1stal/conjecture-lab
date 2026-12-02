module
public import FaceModel
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
@[expose] public section
open Finset
namespace FSPrefix
noncomputable section
variable {E B:Type} [Fintype E] [Fintype B] [DecidableEq B]

def blockSum (f:E→B) : (E→ℝ) →ₗ[ℝ] (B→ℝ) where
  toFun v b:= ∑ e:E, if f e=b then v e else 0
  map_add' v w:=by
    funext b
    change (∑e:E,if f e=b then v e+w e else 0) =
      (∑e:E,if f e=b then v e else 0)+(∑e:E,if f e=b then w e else 0)
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro e _
    split_ifs <;> simp
  map_smul' c v:=by
    funext b
    change (∑e:E,if f e=b then c*v e else 0)=c*(∑e:E,if f e=b then v e else 0)
    rw [mul_sum]
    apply sum_congr rfl
    intro e _
    split_ifs <;> simp

omit [Fintype B] in theorem blockSum_apply (f:E→B)(v:E→ℝ)(b:B) :
    blockSum f v b = ∑e:E,if f e=b then v e else 0 := rfl

omit [Fintype B] in theorem blockSum_surj (f:E→B)(hf:Function.Surjective f) : Function.Surjective (blockSum f) := by
  classical
  choose g hg using hf
  have hinj:Function.Injective g:=fun x y h=>by simpa [hg] using congrArg f h
  intro w
  let v:E→ℝ:=fun e=>if e=g (f e) then w (f e) else 0
  refine ⟨v,?_⟩
  funext b
  rw [blockSum_apply]
  rw [Finset.sum_eq_single (g b)]
  · simp [v,hg]
  · intro e _ hne
    by_cases h:f e=b
    · simp [v,h,hne]
    · simp [h]
  · simp

theorem blockSum_total (f:E→B)(v:E→ℝ) :
    (∑b:B,blockSum f v b)=∑e:E,v e := by
  simp only [blockSum_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp

theorem blockSum_ker_finrank (f:E→B)(hf:Function.Surjective f):
    Module.finrank ℝ (LinearMap.ker (blockSum f))=Fintype.card E-Fintype.card B := by
  have h:=LinearMap.finrank_range_add_finrank_ker (blockSum f)
  rw [LinearMap.range_eq_top.mpr (blockSum_surj f hf),finrank_top,
    Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card] at h
  omega

#print axioms blockSum_ker_finrank
end
end FSPrefix
