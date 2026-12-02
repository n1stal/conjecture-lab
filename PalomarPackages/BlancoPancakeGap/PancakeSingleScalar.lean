module

public import PancakeNaturalGeneral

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

theorem single_general_intertwine (x:Fin n) (r:ZMod m) (v:Fin n→ℂ) :
    sectorLap (singleCharge x r) (naturalPull x v)=naturalPull x (naturalMat (root r).re v) := by
  funext p
  unfold naturalPull
  rw [onePos_intertwine x r (fun p=>v p.rev)]
  simpa only [Fin.rev_rev] using revOnePos_natural (root r).re v (p x).rev

theorem single_general_low_orth (x:Fin n) (r:ZMod m) (u:Perm n→ℂ) (lam:ℝ)
    (hL:lam<naturalBeta n (root r).re)
    (he:sectorLap (singleCharge x r) u=fun p=>(lam:ℂ)*u p) :
    ∀ v:Fin n→ℂ,posInner (naturalPull x v) u=0 := by
  intro v
  obtain ⟨w,hw⟩:=natural_general_shift hL v
  have hshift : naturalPull x v=fun p=>
      sectorLap (singleCharge x r) (naturalPull x w) p-(lam:ℂ)*naturalPull x w p := by
    rw [←hw,single_general_intertwine]
    rfl
  rw [hshift,posInner_sub_left,posInner_real_left,sectorInner_symm,he,posInner_real_right,sub_self]

def singleWeight (c:ℝ) (x:Fin n) (p:Perm n) (k:Fin n):ℝ :=
  if (p x).val≤k.val then c else 1

def singleEnergy (c:ℝ) (x:Fin n) (u:Perm n→ℂ):ℝ :=
  ∑ p,∑ k:Fin n,(Complex.normSq (u p)-singleWeight c x p k*(conj (u p)*u (posFlip k p)).re)

theorem singleEnergy_sector (x:Fin n) (r:ZMod m) (u:Perm n→ℂ) :
    posEnergy (singleCharge x r) u=singleEnergy (root r).re x u := by
  rw [posEnergy_expand]
  unfold singleEnergy
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro k hk
  unfold weight singleWeight
  rw [chargeSum_single]
  split_ifs <;> simp

theorem singleEnergy_affine (a c d:ℝ) (x:Fin n) (u:Perm n→ℂ) :
    singleEnergy (a*c+(1-a)*d) x u=a*singleEnergy c x u+(1-a)*singleEnergy d x u := by
  unfold singleEnergy
  simp_rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro k hk
  unfold singleWeight
  split_ifs <;> ring

theorem singleEnergy_zero_form (x:Fin n) (u:Perm n→ℂ) :
    singleEnergy 0 x u=
      (∑ p:Perm n,((n-(p x).val:ℕ):ℝ)*Complex.normSq (u p))+
      ∑ p:Perm n,∑k:Fin n,if k.val<(p x).val then unsignedEdge u p k else 0 := by
  unfold singleEnergy singleWeight
  have hpoint (p:Perm n) (k:Fin n):
      Complex.normSq (u p)-(if (p x).val≤k.val then (0:ℝ) else 1)*(conj (u p)*u (posFlip k p)).re =
      (if (p x).val≤k.val then Complex.normSq (u p) else 0)+
      (if k.val<(p x).val then unsignedLocal u p k else 0) := by
    by_cases h:(p x).val≤k.val
    · simp [h,Nat.not_lt_of_ge h]
    · have ht:k.val<(p x).val:=Nat.lt_of_not_ge h
      simp only [ite_eq_right h,ite_eq_left ht,one_mul,zero_add,unsignedLocal]
      simp [Complex.normSq_apply,Complex.mul_re,Complex.sub_re,Complex.sub_im]
      ring
  simp_rw [hpoint,sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro p hp
    rw [←sum_filter]
    have he : (univ.filter (fun k:Fin n=>(p x).val≤k.val))=Finset.Ici (p x):=by
      ext k
      simp
    rw [he,sum_const,Fin.card_Ici,nsmul_eq_mul]
  · rw [sum_comm]
    conv_rhs=>rw [sum_comm]
    apply sum_congr rfl
    intro k hk
    have he : (∑ p:Perm n,if k.val<(p x).val then unsignedLocal u (posFlip k p) k else 0)=
        ∑ p:Perm n,if k.val<(p x).val then unsignedLocal u p k else 0 := by
      calc
        _=∑ p:Perm n,if k.val<(posFlip k p x).val then unsignedLocal u (posFlip k p) k else 0:=by
          apply sum_congr rfl
          intro p hp
          have h : k.val<(posFlip k p x).val↔k.val<(p x).val:=by
            rw [posFlip_apply]
            have :=reverseAt_touched k (p x)
            omega
          by_cases ht:k.val<(p x).val
          · rw [ite_eq_left ht,ite_eq_left (h.mpr ht)]
          · rw [ite_eq_right ht,ite_eq_right (fun hh=>ht (h.mp hh))]
        _=_:=(posFlipEquiv k).sum_comp (fun p=>if k.val<(p x).val then unsignedLocal u p k else 0)
    have hE : (∑ p:Perm n,if k.val<(p x).val then unsignedEdge u p k else 0)=
        (1/2:ℝ)*((∑ p:Perm n,if k.val<(p x).val then unsignedLocal u p k else 0)+
          ∑ p:Perm n,if k.val<(p x).val then unsignedLocal u (posFlip k p) k else 0) := by
      rw [mul_add,mul_sum,mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro p hp
      by_cases h:k.val<(p x).val
      · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,unsignedEdge_sym]
        ring
      · rw [ite_eq_right h,ite_eq_right h,ite_eq_right h]
        ring
    rw [hE,he]
    ring

theorem singleEnergy_zero_lower (x:Fin (n+1)) (u:Perm (n+1)→ℂ)
    (ht:tailPermMean x u=0) :
    2*posNorm u≤singleEnergy 0 x u := by
  rw [singleEnergy_zero_form,posNorm_eq_normSq]
  have hk : (2:ℝ)*(∑ p:Perm (n+1),Complex.normSq (u p)) ≤
      (∑ p:Perm (n+1),((n+1-(p x).val:ℕ):ℝ)*Complex.normSq (u p))+tailPermNorm x u := by
    rw [tailPerm_filter_norm,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro p hp
    by_cases hl:p x=Fin.last n
    · rw [ite_eq_left hl,hl]
      simp
      ring_nf
      linarith
    · rw [ite_eq_right hl,add_zero]
      have h0:(p x).val<n:=by
        have hh: (p x).val≠n:=fun he=>hl (Fin.ext he)
        have := (p x).isLt
        omega
      apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
      exact_mod_cast (show 2≤n+1-(p x).val by omega)
  have htE:tailPermNorm x u≤tailPermEnergy x u :=
    tailPerm_bound x u (unsigned_gap_all n) ht
  have hrest:tailPermEnergy x u≤∑ p:Perm (n+1),∑ k:Fin (n+1),
      if k.val<(p x).val then unsignedEdge u p k else 0 := by
    rw [tailPerm_filter_energy]
    apply sum_le_sum
    intro p hp
    by_cases h:p x=Fin.last n
    · rw [ite_eq_left h,h,Fin.sum_univ_castSucc]
      have hh:∀k:Fin n,k.castSucc.val<(Fin.last n).val:=fun k=>k.isLt
      simp_rw [ite_eq_left (hh _)]
      simp
    · rw [ite_eq_right h]
      apply sum_nonneg
      intro k hk
      split_ifs
      · unfold unsignedEdge
        exact div_nonneg (Complex.normSq_nonneg _) (by norm_num)
      · exact le_rfl
  linarith

/-- General negative single-charge sector: low eigenvalues must come
from the natural scalar block, under the explicit convex lower test. -/
theorem single_negative_lower (x:Fin (n+1)) (r:ZMod m) (a:ℝ)
    (ha:0≤a) (ha1:a≤1) (hroot:(root r).re= -a)
    (hcheck:naturalBeta (n+1) (-a)≤a*beta2 (n+1)+(1-a)*2) :
    ∀u:Perm (n+1)→ℂ,naturalBeta (n+1) (-a)*posNorm u≤posEnergy (singleCharge x r) u := by
  apply sector_bound_of_eigen
  intro lam u hu he
  by_contra hbad
  have hl:lam<naturalBeta (n+1) (-a):=lt_of_not_ge hbad
  have horth:=single_general_low_orth x r u lam (by rw[hroot];exact hl) he atZero
  have ht:tailPermMean x u=0:=by rw [tailPermMean_inner];exact horth
  have hZ:=singleEnergy_zero_lower x u ht
  have hB:=sector_burnt_nonzero (singleCharge x (1:ZMod 2))
    (by intro hz; have hh:=congrFun hz x; simp[singleCharge] at hh) (by omega) u
  rw [singleEnergy_sector,root_one_two_re] at hB
  have hE:=posEnergy_eigen _ _ lam he
  rw [singleEnergy_sector,hroot] at hE
  have hmix:singleEnergy (-a) x u=a*singleEnergy (-1) x u+(1-a)*singleEnergy 0 x u:=by
    convert singleEnergy_affine a (-1) 0 x u using 1 <;> ring
  rw [hmix] at hE
  have hN:=posNorm_pos hu
  have h1:=mul_le_mul_of_nonneg_left hB ha
  have h2:=mul_le_mul_of_nonneg_left hZ (sub_nonneg.mpr ha1)
  nlinarith [mul_le_mul_of_nonneg_right hcheck hN.le,mul_lt_mul_of_pos_right hl hN]

end
end Pancake
