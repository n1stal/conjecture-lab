module

public import PancakeAbsSparse
public import PancakeSparseCounts
public import FiveBetaAnalytic
public import PositiveEndpoint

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
variable {n:ℕ}

theorem naturalBeta_zero_lower (hn:0<n):1≤naturalBeta n 0:=by
  apply naturalBeta_bound_of_form 0 1 hn
  intro v
  unfold naturalEnergy naturalMat
  simp only[Complex.ofReal_zero,zero_mul,sub_zero,Complex.re_sum]
  rw[naturalNorm_eq_norm_sq,one_mul]
  apply sum_le_sum
  intro i hi
  have he:(conj (v i)*((↑(i.val+1:ℕ):ℂ)*v i)).re=(i.val+1:ℕ)*‖v i‖^2:=by
    rw[Complex.sq_norm]
    simp[Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    ring
  rw[he]
  have hN:0≤‖v i‖^2:=sq_nonneg _
  have hiR:(1:ℝ)≤(i.val+1:ℕ):=by exact_mod_cast (by omega:1≤ i.val+1)
  nlinarith

theorem gamma_le_natural (hn:2≤n) (G:ℝ) (hG:∀v:PairState n→ℝ,G*pairNorm v≤pairEnergy b5 v)
    (hG1:G≤1) (c:ℝ) (hc:0≤c) (hcB:c≤b5):G≤naturalBeta n c:=by
  have hb:0<b5:=by linarith[b5_bounds.1]
  have hb1:b5<1:=by linarith[b5_bounds.2]
  obtain ⟨v,hv,hN,hE⟩:=pair_strict_positive_endpoint hn b5 hb hb1
  have hB:G<naturalBeta n b5:=by
    have h:=lt_of_le_of_lt (hG v) hE
    by_contra hbad
    exact not_lt_of_ge (mul_le_mul_of_nonneg_right (le_of_not_gt hbad) hN.le) h
  let a:ℝ:=1-c/b5
  have ha:0≤a:=by unfold a;apply sub_nonneg.mpr;apply (div_le_iff₀ hb).2;simpa using hcB
  have ha1:a≤1:=by unfold a;linarith[div_nonneg hc hb.le]
  have he:a*0+(1-a)*b5=c:=by unfold a;field_simp [hb.ne'];ring
  have h:=naturalBeta_endpoint_lower 0 b5 a (by omega:0<n) ha ha1
  rw[he] at h
  exact le_trans (le_min (le_trans hG1 (naturalBeta_zero_lower (by omega))) hB.le) h

theorem five_any_abs_bound (hn:2≤n) (A G:ℝ) (hGA:G≤A) (hG1:G≤1)
    (hG:∀v:PairState n→ℝ,G*pairNorm v≤pairEnergy b5 v)
    (hHard:∀r:Fin n→ZMod 5,hardCharge r→∀v:Perm n→ℝ,A*absPosNorm v≤absPosEnergy r v)
    (r:Fin n→ZMod 5) (hr:0<chargeCount r) (v:Perm n→ℝ):
    G*absPosNorm v≤absPosEnergy r v:=by
  have hN:0≤absPosNorm v:=sum_nonneg fun _ _=>sq_nonneg _
  by_cases hh:hardCharge r
  · exact le_trans (mul_le_mul_of_nonneg_right hGA hN) (hHard r hh v)
  · have hq:chargeCount r=1∨(chargeCount r=2∧chargeTotal r=0):=by
      unfold hardCharge at hh
      by_cases h1:chargeCount r=1
      · exact Or.inl h1
      · have h2:chargeCount r=2:=by by_contra h;exact hh (Or.inl (by omega))
        right
        refine ⟨h2,?_⟩
        by_contra hz
        exact hh (Or.inr ⟨h2,hz⟩)
    rcases hq with h1|⟨h2,ht⟩
    · obtain ⟨x,t,ht,he⟩:=chargeCount_single r h1
      rw[he]
      have hC:=gamma_le_natural hn G hG hG1 |(root t).re| (abs_nonneg _) (abs_root5_le_b t ht)
      exact le_trans (mul_le_mul_of_nonneg_right hC hN) (abs_single_lower x t v)
    · obtain ⟨x,y,t,hxy,ht,he⟩:=chargeCount_opposite r h2 ht
      rw[he]
      exact abs_opposite5_lower x y hxy t ht G hG v

theorem abs_pair_lift_energy (x y:Fin n) (hxy:x≠y) (v:PairState n→ℝ):
    absPosEnergy (oppositeCharge x y (2:ZMod 5)) (fun p=>v (pairProject x y hxy p))=
      (pairFiberSize x y hxy:ℝ)*pairEnergy b5 v:=by
  unfold absPosEnergy
  have hb:0≤b5:=by linarith[b5_bounds.1]
  have hw (p:Perm n) (k:Fin n):
      |weight (oppositeCharge x y (2:ZMod 5)) p k|=pairWeight b5 (pairProject x y hxy p) k:=by
    rw[opposite_weight_general x y hxy 2 p k,root5_two_re]
    unfold pairWeight
    split_ifs <;> simp [abs_of_nonneg hb]
  simp_rw[hw,pairProject_flip]
  rw[sum_pairProject x y hxy (fun q=>∑k:Fin n,((v q)^2-pairWeight b5 q k*v q*v (pairFlip q k)))]
  simp[pairEnergy,nsmul_eq_mul]

theorem gamma_from_abs_lift (hn:2≤n) (G:ℝ)
    (h:∀r:Fin n→ZMod 5,(∃x y:Fin n,x≠y∧r=oppositeCharge x y (2:ZMod 5))→
      ∀v:Perm n→ℝ,G*absPosNorm v≤absPosEnergy r v):
    ∀v:PairState n→ℝ,G*pairNorm v≤pairEnergy b5 v:=by
  let x:Fin n:=⟨0,by omega⟩
  let y:Fin n:=⟨1,by omega⟩
  have hxy:x≠y:=by intro he;have hh:=congrArg Fin.val he;change (0:ℕ)=1 at hh;omega
  intro v
  have hE:=h (oppositeCharge x y (2:ZMod 5)) ⟨x,y,hxy,rfl⟩ (fun p=>v (pairProject x y hxy p))
  have hN:absPosNorm (fun p=>v (pairProject x y hxy p))=(pairFiberSize x y hxy:ℝ)*pairNorm v:=by
    unfold absPosNorm
    rw[sum_pairProject x y hxy (fun q=>(v q)^2)]
    simp[pairNorm,nsmul_eq_mul]
  rw[hN,abs_pair_lift_energy] at hE
  have hp:0<(pairFiberSize x y hxy:ℝ):=by exact_mod_cast pairFiberSize_pos x y hxy
  by_contra hh
  have hc:=mul_lt_mul_of_pos_left (lt_of_not_ge hh) hp
  nlinarith

end
end Pancake
