module

public import AbsWords

@[expose] public section

-- These options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
namespace Pancake
open scoped BigOperators
open Finset
noncomputable section
variable {n m:ℕ}

/-- State-dependent subset of prefix inversions, closed under each selected involution. -/
theorem selected_energy_le (r:Fin n→ZMod 5) (u:Perm n→ℝ)
    (cut:Perm n→Fin m→Fin n) (hinj:∀p,Function.Injective (cut p))
    (hinv:∀p j,cut (posFlip (cut p j) p) j=cut p j):
    (∑ p:Perm n,∑ j:Fin m,((u p)^2-|weight r p (cut p j)| * u p * u (posFlip (cut p j) p)))
      ≤absPosEnergy r u := by
  classical
  let picked (p:Perm n) (k:Fin n):Prop:=∃ j:Fin m,cut p j=k
  let F (p:Perm n) (k:Fin n):ℝ:=(u p)^2-|weight r p k| * u p*u (posFlip k p)
  have hstable (p:Perm n) (k:Fin n):picked (posFlip k p) k↔picked p k:=by
    constructor
    · rintro ⟨j,hj⟩
      refine ⟨j,?_⟩
      have h:=hinv (posFlip k p) j
      rw [hj,posFlip_involutive] at h
      exact h
    · rintro ⟨j,hj⟩
      exact ⟨j,by rw [←hj,hinv]⟩
  have hsum (p:Perm n) : (∑j:Fin m,F p (cut p j))=
      ∑k:Fin n,if picked p k then F p k else 0 :=by
    rw[←sum_filter]
    have he:(univ.filter fun k:Fin n=>picked p k)=univ.image (cut p):=by
      ext k
      simp [picked]
    rw[he,sum_image]
    exact fun _ _ _ _ h=>hinj p h
  have hpair (p:Perm n) (k:Fin n) : 0≤ F p k+F (posFlip k p) k :=by
    unfold F
    rw[weight_flip,posFlip_involutive]
    have h1:0≤|weight r p k|:=abs_nonneg _
    have h2:0≤1-|weight r p k|:=sub_nonneg.mpr (abs_weight_le_one _ _ _)
    nlinarith only [mul_nonneg h1 (sq_nonneg (u p-u (posFlip k p))),
      mul_nonneg h2 (add_nonneg (sq_nonneg (u p)) (sq_nonneg (u (posFlip k p))))]
  let H (p:Perm n) (k:Fin n):ℝ:=if picked p k then 0 else F p k
  have hrest:0≤∑p:Perm n,∑k:Fin n,H p k :=by
    rw[sum_comm]
    apply sum_nonneg
    intro k _
    have he:(∑p:Perm n,H (posFlip k p) k)=∑p,H p k:=
      Equiv.sum_comp ((posFlip_involutive k).toPerm (posFlip k)) (fun p=>H p k)
    have hh:0≤∑p:Perm n,(H p k+H (posFlip k p) k):=by
      apply sum_nonneg
      intro p _
      unfold H
      by_cases h:picked p k
      · simp[h,(hstable p k).mpr h]
      · simpa[h,not_congr (hstable p k) |>.mpr h] using hpair p k
    rw[sum_add_distrib,he] at hh
    linarith
  change (∑p,∑j:Fin m,F p (cut p j))≤∑p,∑k:Fin n,F p k
  simp_rw[hsum]
  have he : (∑p:Perm n,∑k:Fin n,if picked p k then F p k else 0)+(∑p:Perm n,∑k:Fin n,H p k)=∑p,∑k:Fin n,F p k:=by
    rw[←sum_add_distrib]
    apply sum_congr rfl
    intro p _
    rw[←sum_add_distrib]
    apply sum_congr rfl
    intro k _
    unfold H
    split_ifs <;> simp
  linarith
#print axioms selected_energy_le
end
end Pancake
