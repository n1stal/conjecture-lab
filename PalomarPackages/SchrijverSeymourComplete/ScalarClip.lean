module
public import DetModel
@[expose] public section
noncomputable section
open Set Submodule BigOperators
namespace DeterminantalKneser
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- Nonconstant scalar-wise multiplication preserving a subspace forces
    a nontrivial coordinate clipping to preserve it too. -/
theorem scalar_constant_of_noClip (D : Submodule K (I → K)) (hD : NoClip D)
    (c : I → K) (hstab : ∀ x ∈ D, (fun i => c i * x i) ∈ D) :
    ∀ a b : I, c a = c b := by
  classical
  intro a b
  by_contra hab
  let A : Finset I := Finset.univ.filter (fun i => c i = c a)
  have ha : a ∈ A := by simp [A]
  have hb : b ∉ A := by simp [A,Ne.symm hab]
  have Hprod : ∀ S : Finset I, ∀ x ∈ D,
      (fun i => (∏ j ∈ S, (c i-c j)/(c a-c j))*x i) ∈ D := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro x hx; simpa using hx
    | @insert j S hj ih =>
      intro x hx
      let y : I → K := (c a-c j)⁻¹ • ((fun i => c i*x i)-c j • x)
      have hy : y ∈ D := D.smul_mem _ (D.sub_mem (hstab x hx) (D.smul_mem _ hx))
      have HH := ih y hy
      convert HH using 1
      funext i
      simp [Finset.prod_insert hj,y,div_eq_mul_inv]
      ring
  obtain ⟨x,hx,houtside⟩ := hD A ⟨a,ha⟩ (fun h => hb (h ▸ Finset.mem_univ b))
  have hh := Hprod (Finset.univ \ A) x hx
  apply houtside
  convert hh using 1
  funext i
  rw [clip_apply]
  by_cases hi : i ∈ A
  · have he : c i = c a := by simpa [A] using hi
    have hp : ∏ j ∈ Finset.univ \ A, (c i-c j)/(c a-c j) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      have hjn : c j ≠ c a := by
        have := (Finset.mem_sdiff.mp hj).2
        simpa [A] using this
      rw [he,div_self (sub_ne_zero.mpr (Ne.symm hjn))]
    simp [hi,hp]
  · have hp : ∏ j ∈ Finset.univ \ A, (c i-c j)/(c a-c j) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,hi⟩)
      simp
    simp [hi,hp]

end DeterminantalKneser
