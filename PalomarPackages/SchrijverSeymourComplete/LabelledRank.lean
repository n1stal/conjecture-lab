module
public import Labelled
public import Mathlib.LinearAlgebra.Pi
@[expose] public section
noncomputable section
open Set Submodule BigOperators
namespace DeterminantalKneser
variable {K E G I : Type*} [Field K] [AddCommGroup G] [Fintype G] [DecidableEq G]
variable [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
variable {r : ℕ}
set_option linter.unusedSectionVars false

def classSpan (v : E→Fin r→K) (w : E→G) (g : G) : Submodule K (Fin r→K) :=
  span K (v '' {e | w e=g})

def classMap (v : E→Fin r→K) (w : E→G) :
    (E→K) →ₗ[K] (G→Fin r→K) :=
  ∑ e:E, (LinearMap.proj e).smulRight (Pi.single (w e) (v e))

@[simp] theorem classMap_apply (v : E→Fin r→K) (w : E→G) (x : E→K) :
    classMap v w x = ∑ e, x e • Pi.single (w e) (v e) := by
  simp [classMap,LinearMap.sum_apply]

@[simp] theorem classMap_single (v : E→Fin r→K) (w : E→G) (e : E) :
    classMap v w (Pi.single e 1) = Pi.single (w e) (v e) := by
  rw [classMap_apply,Finset.sum_eq_single e]
  · simp
  · intro a _ ha
    simp [Pi.single_eq_of_ne ha]
  · simp

theorem classMap_range (v : E→Fin r→K) (w : E→G) :
    (classMap v w).range = Submodule.pi Set.univ (classSpan v w) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    apply Submodule.mem_pi.mpr
    intro g _
    rw [classMap_apply,Finset.sum_apply]
    apply Submodule.sum_mem
    intro e _
    by_cases he : w e=g
    · simp only [he,Pi.smul_apply,Pi.single_eq_same]
      exact (classSpan v w g).smul_mem _ (subset_span ⟨e,he,rfl⟩)
    · simp [Pi.single_eq_of_ne (Ne.symm he)]
  · intro y hy
    have each : ∀ g, Pi.single g (y g) ∈ (classMap v w).range := by
      intro g
      have hY := (Submodule.mem_pi.mp hy) g (Set.mem_univ g)
      let m : (Fin r→K) →ₗ[K] (G→Fin r→K) := LinearMap.single K (fun _ => Fin r→K) g
      have h : classSpan v w g ≤ ((classMap v w).range).comap m := by
        apply span_le.mpr
        rintro _ ⟨e,he,rfl⟩
        change Pi.single g (v e) ∈ (classMap v w).range
        exact ⟨Pi.single e 1,by rw [classMap_single,he]⟩
      exact h hY
    have H := (classMap v w).range.sum_mem (fun g (_ : g ∈ Finset.univ) => each g)
    have he : (∑ g:G, Pi.single g (y g)) = y := LinearMap.sum_single_apply (fun _ : G => Fin r→K) y
    rwa [he] at H

/-- Apply the abstract Fourier basis independently to every vector coordinate. -/
def fourierTransform (b : Module.Basis G K (I→K)) (r : ℕ) :
    (G→Fin r→K) ≃ₗ[K] (I→Fin r→K) where
  toFun x i j := ∑ g, x g j * b g i
  invFun y g j := b.repr (fun i => y i j) g
  left_inv x := by
    ext g j
    change b.repr (fun i => ∑ g, x g j*b g i) g = x g j
    have he : (fun i => ∑ g, x g j*b g i) = ∑ g,x g j • b g := by
      ext i; simp [smul_eq_mul]
    rw [he]
    exact congrFun (b.repr_sum_self (fun g => x g j)) g
  right_inv y := by
    ext i j
    have he := congrFun (b.sum_repr (fun i => y i j)) i
    simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using he
  map_add' x y := by
    ext i j
    simp [add_mul,Finset.sum_add_distrib]
  map_smul' c x := by
    ext i j
    simp [smul_eq_mul,Finset.mul_sum,mul_assoc]

@[simp] theorem fourierTransform_apply (b : Module.Basis G K (I→K))
    (x : G→Fin r→K) (i:I) (j:Fin r) :
    fourierTransform b r x i j = ∑ g, x g j*b g i := rfl

theorem labelled_joint (b : Module.Basis G K (I→K))
    (v : E→Fin r→K) (w : E→G) :
    LinearMap.pi (labelledMap b v w) = (fourierTransform b r).toLinearMap.comp (classMap v w) := by
  classical
  ext x i j
  simp only [LinearMap.pi_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
    fourierTransform_apply, classMap_apply,labelledMap_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_eq_single (w e)]
  · simp
    ring
  · intro g _ hg
    simp [Pi.single_eq_of_ne hg]
  · simp

/-- The product submodule and the product of its coordinate spaces are equivalent. -/
def productEquiv (U : G→Submodule K (Fin r→K)) :
    (Submodule.pi Set.univ U) ≃ₗ[K] ((g:G)→ U g) where
  toFun x g := ⟨x.1 g,(Submodule.mem_pi.mp x.2) g (Set.mem_univ g)⟩
  invFun x := ⟨fun g => x g,(Submodule.mem_pi.mpr fun g _ => (x g).2)⟩
  left_inv x := by ext; rfl
  right_inv x := by ext; rfl
  map_add' x y := by ext; rfl
  map_smul' c x := by ext; rfl

theorem labelled_rank (b : Module.Basis G K (I→K)) (v : E→Fin r→K) (w : E→G) :
    Module.finrank K (LinearMap.pi (labelledMap b v w)).range =
      ∑ g, Module.finrank K (classSpan v w g) := by
  rw [labelled_joint, LinearMap.range_comp]
  rw [(fourierTransform b r).finrank_map_eq, classMap_range]
  rw [(productEquiv (classSpan v w)).finrank_eq, Module.finrank_pi_fintype]

end DeterminantalKneser
