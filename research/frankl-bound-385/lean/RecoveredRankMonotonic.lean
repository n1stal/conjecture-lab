import RecoveredPosteriorConvex
import RecoveredRankBernstein
open scoped BigOperators
open Real
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000
namespace FranklEntropy
attribute [local instance] Classical.propDecidable
variable {Ω:Type}[Fintype Ω]

def orderRead {n:ℕ}(read:Ω→Fin n→Bool)(σ:Equiv.Perm (Fin n))(ω:Ω)(i:Fin n):Bool:=
  read ω (σ i)

def permutationProfile {n:ℕ}(P:Law Ω)(read:Ω→Fin n→Bool)
    (σ:Equiv.Perm (Fin n))(i:Fin n)(φ:ℝ→ℝ):ℝ:=
  posteriorMoment P (bit (orderRead read σ) i) (history (orderRead read σ) i) φ

def meanRankProfile {n:ℕ}(P:Law Ω)(read:Ω→Fin n→Bool)(i:Fin n)(φ:ℝ→ℝ):ℝ:=
  (∑σ:Equiv.Perm (Fin n),permutationProfile P read σ i φ)/Fintype.card (Equiv.Perm (Fin n))

/-- Moving the target from earlier slot i into later slot j leaves
every earlier observation in place. Convexity of φ now gives a native
posterior comparison, with no artificial independent prefix. -/
theorem swap_prefix_profile {n:ℕ}(P:Law Ω)(read:Ω→Fin n→Bool)(σ:Equiv.Perm (Fin n))
    (i j:Fin n)(hij:i<j)(φ:ℝ→ℝ)(hc:ConvexOn ℝ (Set.Icc 0 1) φ):
    permutationProfile P read σ i φ≤permutationProfile P read (Equiv.swap i j |>.trans σ) j φ:=by
  let τ:Equiv.Perm (Fin n):=(Equiv.swap i j).trans σ
  have hb:bit (orderRead read τ) j=bit (orderRead read σ) i:=by
    funext ω
    simp [bit,orderRead,τ]
  let e:(Fin j.val→Bool)→(Fin i.val→Bool):=fun a b=>a (b.castLT (lt_trans b.isLt hij))
  have hu:history (orderRead read σ) i=e∘history (orderRead read τ) j:=by
    funext ω k
    unfold e history orderRead τ
    simp only [Function.comp_apply,Equiv.trans_apply]
    congr 2
    have ki:(k.castLT (lt_trans k.isLt i.isLt):Fin n)≠i:=by
      intro hh
      exact (Nat.ne_of_lt k.isLt) (congrArg Fin.val hh)
    have kj:(k.castLT (lt_trans k.isLt i.isLt):Fin n)≠j:=by
      intro hh
      exact (Nat.ne_of_lt (lt_trans k.isLt hij)) (congrArg Fin.val hh)
    exact (Equiv.swap_apply_of_ne_of_ne ki kj).symm
  unfold permutationProfile
  rw [←hb,hu]
  exact posteriorMoment_refine P _ _ e φ hc

theorem meanRankProfile_monotone {n:ℕ}(P:Law Ω)(read:Ω→Fin n→Bool)
    (φ:ℝ→ℝ)(hc:ConvexOn ℝ (Set.Icc 0 1) φ):
    Monotone (fun i:Fin n=>meanRankProfile P read i φ):=by
  intro i j hij
  rcases hij.eq_or_lt with e|hlt
  · subst j;rfl
  let E:Equiv.Perm (Equiv.Perm (Fin n)):=
    { toFun:=fun σ=>(Equiv.swap i j).trans σ
      invFun:=fun σ=>(Equiv.swap i j).trans σ
      left_inv:=by intro σ;ext k;simp
      right_inv:=by intro σ;ext k;simp }
  have hS:(∑σ:Equiv.Perm (Fin n),permutationProfile P read σ i φ)≤
      ∑σ:Equiv.Perm (Fin n),permutationProfile P read (E σ) j φ:=
    Finset.sum_le_sum (fun σ _=>swap_prefix_profile P read σ i j hlt φ hc)
  have hR:(∑σ:Equiv.Perm (Fin n),permutationProfile P read (E σ) j φ)=
      ∑σ:Equiv.Perm (Fin n),permutationProfile P read σ j φ:=
    Equiv.sum_comp E (fun σ=>permutationProfile P read σ j φ)
  unfold meanRankProfile
  rw [hR] at hS
  exact div_le_div_of_nonneg_right hS (Nat.cast_nonneg _)

#print axioms meanRankProfile_monotone
end FranklEntropy
