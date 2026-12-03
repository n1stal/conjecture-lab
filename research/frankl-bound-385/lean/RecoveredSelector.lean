import RecoveredPhysicalCut
import RecoveredRankFubini
open Real
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000
namespace FranklEntropy.RecoveredMask
open FranklRecovery.Rank

theorem bitProduct_mass {n:ℕ}(L:Fin n→Law Bool)(x:Fin n→Bool):
    (bitProduct n L).mass x=∏i,(L i).mass (x i):=by
  induction n with
  | zero =>
    rw [bitProduct]
    simp [uniformLaw]
  | succ n ih =>
    rw [bitProduct,Fin.prod_univ_castSucc]
    have E:(push (independent (bitProduct n (fun i=>L i.castSucc)) (L (Fin.last n))) (splitLast n).symm).mass x=
      (independent (bitProduct n (fun i=>L i.castSucc)) (L (Fin.last n))).mass (splitLast n x):=by
      conv_lhs=>rw [show x=(splitLast n).symm (splitLast n x) from ((splitLast n).symm_apply_apply x).symm]
      exact pushMass_at_inj _ (splitLast n).symm.injective _
    rw [E]
    change (bitProduct n (fun i=>L i.castSucc)).mass (fun j=>x j.castSucc)*(L (Fin.last n)).mass (x (Fin.last n))=_
    rw [ih]

theorem bernMask_mass {n:ℕ}{t:ℝ}(t0:0≤t)(t1:t≤1)(d:Fin n→Bool):
    (bitProduct n (fun _=>bern t t0 t1)).mass d=t^(heldCount d)*(1-t)^(n-heldCount d):=by
  rw [bitProduct_mass]
  have E(i:Fin n):(bern t t0 t1).mass (d i)=if d i=false then t else 1-t:=by
    cases h:d i <;> simp [h,bern_false,bern_true]
  simp_rw [E,Finset.prod_ite]
  simp only [Finset.prod_const]
  have hC:(Finset.univ.filter (fun i:Fin n=>d i=false)).card=heldCount d:=by
    exact (Fintype.card_of_subtype _ (by simp)).symm
  have hR:(Finset.univ.filter (fun i:Fin n=>¬d i=false)).card=n-heldCount d:=by
    have H:=Finset.card_filter_add_card_filter_not (s:=(Finset.univ:Finset (Fin n))) (fun i=>d i=false)
    rw [hC,Finset.card_univ,Fintype.card_fin] at H
    omega
  rw [hC,hR]

/-- Every deterministic mask→order selector has a physical inequality.
Its consequence for the genuinely randomized order follows by maximizing
the *full* local expression per mask. No assumption that the mask
determines the order, and no mixed-entropy equality. -/
theorem random_order_budget {n:ℕ}{t:ℝ}(t0:0≤t)(t1:t≤1)
    (G:(Fin n→Bool)→Equiv.Perm (Fin n)→ℝ)(C:ℝ)
    (h:∀s:(Fin n→Bool)→Equiv.Perm (Fin n),
      (∑d,(bitProduct n (fun _=>bern t t0 t1)).mass d*G d (s d))≤C):
    (∑k:Fin (n+1),mass n k t/(n.factorial:ℝ)*
      ∑σ:Equiv.Perm (Fin n),G (maskAt n k σ) σ)≤C:=by
  classical
  let sel(d:Fin n→Bool):Equiv.Perm (Fin n):=
    (Finset.exists_mem_eq_sup' Finset.univ_nonempty (G d)).choose
  have hmax(d:Fin n→Bool)(σ:Equiv.Perm (Fin n)):G d σ≤G d (sel d):=by
    have E:Finset.univ.sup' Finset.univ_nonempty (G d)=G d (sel d):=
      (Finset.exists_mem_eq_sup' Finset.univ_nonempty (G d)).choose_spec.2
    rw [←E]
    exact Finset.le_sup' _ (Finset.mem_univ σ)
  have H:=h sel
  simp_rw [bernMask_mass] at H
  rw [mask_weighted_sum] at H
  rw [←Fin.sum_univ_eq_sum_range] at H
  refine le_trans ?_ H
  apply Finset.sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun σ _=>hmax (maskAt n k σ) σ))
  exact div_nonneg (mass_nonneg _ _ ⟨t0,t1⟩) (Nat.cast_nonneg _)

#print axioms bitProduct_mass
#print axioms bernMask_mass
#print axioms random_order_budget
end FranklEntropy.RecoveredMask
