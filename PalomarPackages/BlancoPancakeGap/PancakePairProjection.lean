module

public import PancakeAggregation

@[expose] public section

-- These seven options govern style-only diagnostics, not kernel or axiom checking.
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

def sortPair (p q:Fin n) (h:p≠q) : PairState n :=
  if hp:p.val<q.val then mkPair n p.val q.val hp q.isLt
  else mkPair n q.val p.val (by have hn:p.val≠q.val:=fun he=>h (Fin.ext he);omega) p.isLt

theorem sortPair_lt (p q:Fin n) (h:p≠q) (hp:p.val<q.val) :
    (sortPair p q h).a=p∧(sortPair p q h).b=q := by
  rw [sortPair,dite_eq_left hp]
  exact ⟨Fin.ext rfl,Fin.ext rfl⟩

theorem sortPair_gt (p q:Fin n) (h:p≠q) (hp:q.val<p.val) :
    (sortPair p q h).a=q∧(sortPair p q h).b=p := by
  rw [sortPair,dite_eq_right (by omega)]
  exact ⟨Fin.ext rfl,Fin.ext rfl⟩

theorem sortPair_comm (p q:Fin n) (h:p≠q) : sortPair p q h=sortPair q p h.symm := by
  have hne:p.val≠q.val:=fun he=>h (Fin.ext he)
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · obtain ⟨ha,hb⟩:=sortPair_lt p q h hlt
    obtain ⟨hc,hd⟩:=sortPair_gt q p h.symm hlt
    exact pair_ext _ _ (by rw [ha,hc]) (by rw [hb,hd])
  · obtain ⟨ha,hb⟩:=sortPair_gt p q h hgt
    obtain ⟨hc,hd⟩:=sortPair_lt q p h.symm hgt
    exact pair_ext _ _ (by rw [ha,hc]) (by rw [hb,hd])

theorem sortPair_flip_ordered (a b k:Fin n) (hab:a.val<b.val) :
    sortPair (reverseAt k a) (reverseAt k b)
      (fun he=>Nat.ne_of_lt hab (congrArg Fin.val ((reverseAt_involutive k).injective he))) =
    pairFlip (sortPair a b (fun he=>Nat.ne_of_lt hab (congrArg Fin.val he))) k := by
  let S:=sortPair a b (fun he=>Nat.ne_of_lt hab (congrArg Fin.val he))
  have hSa:S.a=a:=(sortPair_lt a b _ hab).1
  have hSb:S.b=b:=(sortPair_lt a b _ hab).2
  by_cases hboth:b.val≤k.val
  · have ha:a.val≤k.val:=by omega
    have hlt:=both_order a b k hab hboth
    obtain ⟨h1,h2⟩:=sortPair_gt (reverseAt k a) (reverseAt k b) _ hlt
    obtain ⟨h3,h4⟩:=pairFlip_both S k (by rw [hSb];exact hboth)
    apply pair_ext
    · rw [h1,reverseAt_val_le _ _ hboth,h3,hSb]
    · rw [h2,reverseAt_val_le _ _ ha,h4,hSa]
  · by_cases hcross:a.val≤k.val
    · have hkb:k.val<b.val:=Nat.lt_of_not_ge hboth
      have hb:reverseAt k b=b:=Fin.ext (reverseAt_val_gt k b hkb)
      have hlt:(reverseAt k a).val<(reverseAt k b).val:=by rw [hb];exact cross_order a b k hab hcross hkb
      obtain ⟨h1,h2⟩:=sortPair_lt (reverseAt k a) (reverseAt k b) _ hlt
      obtain ⟨h3,h4⟩:=pairFlip_cross S k (by unfold pairCross;rw [hSa,hSb];exact ⟨hcross,hkb⟩)
      apply pair_ext
      · rw [h1,reverseAt_val_le _ _ hcross,h3,hSa]
      · rw [h2,hb,h4,hSb]
    · have hka:k.val<a.val:=Nat.lt_of_not_ge hcross
      have hkb:k.val<b.val:=by omega
      have ha:reverseAt k a=a:=Fin.ext (reverseAt_val_gt k a hka)
      have hb:reverseAt k b=b:=Fin.ext (reverseAt_val_gt k b hkb)
      have hlt:(reverseAt k a).val<(reverseAt k b).val:=by rw [ha,hb];exact hab
      obtain ⟨h1,h2⟩:=sortPair_lt (reverseAt k a) (reverseAt k b) _ hlt
      have hS:=pairFlip_neither S k (by rw [hSa];exact hka)
      apply pair_ext
      · rw [h1,ha,hS,hSa]
      · rw [h2,hb,hS,hSb]

theorem sortPair_flip (a b k:Fin n) (hab:a≠b) :
    sortPair (reverseAt k a) (reverseAt k b) (fun he=>hab ((reverseAt_involutive k).injective he)) =
      pairFlip (sortPair a b hab) k := by
  have hne:a.val≠b.val:=fun he=>hab (Fin.ext he)
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · exact sortPair_flip_ordered a b k hlt
  · rw [sortPair_comm (reverseAt k a) (reverseAt k b),sortPair_comm a b]
    exact sortPair_flip_ordered b a k hgt

def pairProject (x y:Fin n) (hxy:x≠y) (p:Perm n) : PairState n :=
  sortPair (p x) (p y) (fun he=>hxy (p.injective he))

theorem pairProject_flip (x y:Fin n) (hxy:x≠y) (k:Fin n) (p:Perm n) :
    pairProject x y hxy (posFlip k p)=pairFlip (pairProject x y hxy p) k := by
  unfold pairProject
  simp only [posFlip_apply]
  exact sortPair_flip _ _ _ _

theorem pairNorm_aggregate (x y:Fin n) (hxy:x≠y) (u:Perm n→ℂ) :
    pairNorm (aggNorm (pairProject x y hxy) u)=posNorm u := by
  unfold pairNorm
  rw [sum_aggNorm,posNorm_eq_normSq]

theorem sector_pair_aggregate (r:Fin n→ZMod m) (x y:Fin n) (hxy:x≠y) (c:ℝ) (hc:0≤c)
    (u:Perm n→ℂ) (bonus:PairState n→Fin n→ℝ)
    (h:∀p:Perm n,∀k:Fin n,weight r p k*(conj (u p)*u (posFlip k p)).re≤
      pairWeight c (pairProject x y hxy p) k*‖u p‖*‖u (posFlip k p)‖-
        bonus (pairProject x y hxy p) k*Complex.normSq (u p)) :
    pairEnergy c (aggNorm (pairProject x y hxy) u)+
      ∑ q:PairState n,∑ k:Fin n,bonus q k*(aggNorm (pairProject x y hxy) u q)^2 ≤posEnergy r u := by
  have hh:=aggregate_energy (pairProject x y hxy) posFlip (fun k p=>pairFlip p k)
    posFlip_involutive pairFlip_involutive (pairProject_flip x y hxy)
    (weight r) (pairWeight c) bonus (pairWeight_nonneg c hc) u h
  rw [posEnergy_expand]
  unfold pairEnergy
  simpa only [sum_add_distrib] using hh

theorem sector_pair_abs_bound (r:Fin n→ZMod m) (x y:Fin n) (hxy:x≠y) (c:ℝ) (hc:0≤c)
    (h:∀p:Perm n,∀k:Fin n,|weight r p k|≤pairWeight c (pairProject x y hxy p) k)
    (u:Perm n→ℂ) :
    pairEnergy c (aggNorm (pairProject x y hxy) u)≤posEnergy r u := by
  have hh:=sector_pair_aggregate r x y hxy c hc u (fun _ _=>0) (by
    intro p k
    simpa using transfer_abs_norm (weight r p k) (pairWeight c (pairProject x y hxy p) k)
      (u p) (u (posFlip k p)) (h p k))
  simpa using hh

end
end Pancake
