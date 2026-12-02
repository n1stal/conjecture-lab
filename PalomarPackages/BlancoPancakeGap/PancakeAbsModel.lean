module

public import PancakeSix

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
open scoped BigOperators ComplexConjugate
open Finset Complex
noncomputable section
variable {n m:ℕ} [NeZero m]

def absPosEnergy (r:Fin n→ZMod m) (v:Perm n→ℝ):ℝ:=
  ∑ p,∑ k:Fin n,((v p)^2-|weight r p k| *v p*v (posFlip k p))

def absPosNorm (v:Perm n→ℝ):ℝ:=∑p,(v p)^2

theorem absPos_lower_sector (r:Fin n→ZMod m) (u:Perm n→ℂ):
    absPosEnergy r (fun p=>‖u p‖)≤posEnergy r u:=by
  rw[posEnergy_expand]
  unfold absPosEnergy
  apply sum_le_sum
  intro p hp
  apply sum_le_sum
  intro k hk
  rw[Complex.normSq_eq_norm_sq]
  linarith [transfer_abs_norm (weight r p k) |weight r p k| (u p) (u (posFlip k p)) le_rfl]

theorem absPosNorm_sector (u:Perm n→ℂ):absPosNorm (fun p=>‖u p‖)=posNorm u:=by
  rw[posNorm_eq_normSq]
  unfold absPosNorm
  simp_rw[Complex.normSq_eq_norm_sq]

/-- Redundant signed-port deck model, used only to encode the bond orientation.
The weights use arbitrary ZMod m charges but depend solely on positions. -/
def absDeckEnergy (r:Fin n→ZMod m) (f:Deck 2 n→ℂ):ℝ:=
  ∑ g,∑ k:Fin n,(Complex.normSq (f g)-|weight r g.pos k| *(conj (f g)*f (g.flip k 1)).re)

theorem absDeck_lower (r:Fin n→ZMod m) (f:Deck 2 n→ℂ):
    absPosEnergy r (aggNorm (fun g:Deck 2 n=>g.pos) f)≤absDeckEnergy r f:=by
  have h:=aggregate_energy (fun g:Deck 2 n=>g.pos) (fun k g=>g.flip k 1) posFlip
    burnt_involutive posFlip_involutive (fun k g=>rfl)
    (fun g k=>|weight r g.pos k|) (fun p k=>|weight r p k|) (fun _ _=>0)
    (fun p k=>abs_nonneg _) f (by
      intro g k
      simp only[zero_mul,sub_zero]
      exact transfer_abs_norm _ _ _ _ (by rw[abs_abs]))
  simpa[absPosEnergy,absDeckEnergy,mul_assoc] using h

theorem absDeck_norm (f:Deck 2 n→ℂ):
    absPosNorm (aggNorm (fun g:Deck 2 n=>g.pos) f)=allNorm f:=by
  exact sum_aggNorm _ _

def absDeckFiberEnergy (r:Fin (n+1)→ZMod m) (B:Bond (n+1)) (f:Deck 2 (n+1)→ℂ):ℝ:=
  ∑ g:BondFiber B,∑ k:Fin n,
    (Complex.normSq (f g.1)-|weight r g.1.pos (skip (fiberCut B g) k)| *(conj (f g.1)*f (fiberFlip B g k).1).re)

theorem absDeckFiber_energy_inner (r:Fin (n+1)→ZMod m) (B:Bond (n+1))
    (f:Deck 2 (n+1)→ℂ) (g:BondFiber B):
    (∑k:Fin n,(Complex.normSq (f g.1)-|weight r g.1.pos (skip (fiberCut B g) k)| *(conj (f g.1)*f (fiberFlip B g k).1).re))
      =∑ j:Fin (n+1),if B∈allowedSet g.1 j then
          Complex.normSq (f g.1)-|weight r g.1.pos j| *(conj (f g.1)*f (g.1.flip j 1)).re else 0:=by
  rw[←sum_filter]
  apply sum_bij (fun k _=>skip (fiberCut B g) k)
  · intro k hk
    exact mem_filter.mpr ⟨mem_univ _,allowed_of_neCut B g _ (skip_ne _ _)⟩
  · intro k hk l hl he
    exact skip_injective _ he
  · intro j hj
    have hn:j≠fiberCut B g:=(allowed_iff_neCut B g j).mp (mem_filter.mp hj).2
    exact ⟨unskip _ _ hn,mem_univ _,skip_unskip _ _ _⟩
  · intros
    rfl

theorem absDeckFiber_energy_filter (r:Fin (n+1)→ZMod m) (B:Bond (n+1)) (f:Deck 2 (n+1)→ℂ):
    absDeckFiberEnergy r B f=∑g:Deck 2 (n+1),∑j:Fin (n+1),
      if B∈allowedSet g j then Complex.normSq (f g)-|weight r g.pos j| *(conj (f g)*f (g.flip j 1)).re else 0:=by
  classical
  unfold absDeckFiberEnergy
  simp_rw[absDeckFiber_energy_inner]
  let F:Deck 2 (n+1)→ℝ:=fun g=>∑j:Fin (n+1),if B∈allowedSet g j then
      Complex.normSq (f g)-|weight r g.pos j| *(conj (f g)*f (g.flip j 1)).re else 0
  change (∑g:BondFiber B,F g.1)=∑g,F g
  rw[←Finset.sum_subtype (s:=univ.filter (fun g:Deck 2 (n+1)=>B∈bondSet g))
    (by intro g;simp) F]
  rw[sum_filter]
  apply sum_congr rfl
  intro g hg
  by_cases h:B∈bondSet g
  · simp[h]
  · rw[ite_eq_right h]
    unfold F
    symm
    apply sum_eq_zero
    intro j hj
    rw[ite_eq_right (fun he=>h (allowed_subset g j he))]

theorem sum_absDeckFiber_energy (r:Fin (n+1)→ZMod m) (f:Deck 2 (n+1)→ℂ):
    (∑B:Bond (n+1),absDeckFiberEnergy r B f)=(n:ℝ)*absDeckEnergy r f:=by
  classical
  simp_rw[absDeckFiber_energy_filter]
  rw[sum_comm]
  unfold absDeckEnergy
  rw[mul_sum]
  apply sum_congr rfl
  intro g hg
  rw[sum_comm,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw[←sum_filter,sum_const,nsmul_eq_mul]
  have he:(univ.filter (fun B:Bond (n+1)=>B∈allowedSet g j))=allowedSet g j:=by ext B;simp
  rw[he,card_allowedSet]
  simp

end
end Pancake
