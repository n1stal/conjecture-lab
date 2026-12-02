module

public import PancakeUnsigned
public import NaturalUnsigned

@[expose] public section

-- These seven options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

namespace Pancake
open scoped BigOperators ComplexConjugate Matrix ComplexOrder
open Finset Complex Matrix
noncomputable section
variable {n : ℕ}

def permConstant (n:ℕ) : Matrix (Perm n) (Perm n) ℂ :=
  fun _ _=>((Fintype.card (Perm n):ℕ):ℂ)⁻¹

theorem permConstant_hermitian (n:ℕ) : (permConstant n).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro p q
  change conj (((Fintype.card (Perm n):ℕ):ℂ)⁻¹)=_
  simp [permConstant]

theorem permConstant_mulVec (v:Perm n→ℂ) :
    permConstant n *ᵥ v=fun _=>((Fintype.card (Perm n):ℕ):ℂ)⁻¹*∑ p,v p := by
  funext p
  unfold Matrix.mulVec dotProduct permConstant
  rw [mul_sum]

theorem sum_permConstant_mulVec (v:Perm n→ℂ) :
    (∑ p,(permConstant n *ᵥ v) p)=∑ p,v p := by
  rw [permConstant_mulVec,sum_const,nsmul_eq_mul]
  have h : (Fintype.card (Perm n):ℂ)≠0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [card_univ,←mul_assoc,mul_inv_cancel₀ h,one_mul]

theorem unsignedLap_sum_zero (u:Perm n→ℂ) : (∑ p,unsignedLap u p)=0 := by
  unfold unsignedLap
  rw [sum_comm]
  apply sum_eq_zero
  intro k hk
  rw [sum_sub_distrib]
  have h : (∑ p:Perm n,u (posFlip k p))=∑ p,u p :=
    (posFlipEquiv k).sum_comp u
  rw [h,sub_self]

theorem unsigned_bound_of_eigen
    (he:∀ (lam:ℝ) (u:Perm n→ℂ), u≠0 → (∑ p,u p)=0 →
      unsignedLap u=(fun p=>(lam:ℂ)*u p) → 1≤lam) :
    ∀ u:Perm n→ℂ,(∑ p,u p)=0→posNorm u≤unsignedEnergy u := by
  classical
  let A := sectorMatrix (0:Fin n→ZMod 2)
  let B : Matrix (Perm n) (Perm n) ℂ := A-1+permConstant n
  have hA : A.IsHermitian := sectorMatrix_hermitian _
  have hB : B.IsHermitian := (hA.sub Matrix.isHermitian_one).add (permConstant_hermitian n)
  have hsum (v:Perm n→ℂ) : (∑ p,(B*ᵥv) p)=0 := by
    unfold B
    rw [Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec]
    simp only [Pi.add_apply,Pi.sub_apply,sum_add_distrib,sum_sub_distrib]
    rw [sum_permConstant_mulVec]
    have hAv : A*ᵥv=unsignedLap v := by
      unfold A
      rw [sectorMatrix_mulVec,sector_zero_unsigned]
    rw [hAv,unsignedLap_sum_zero]
    ring
  have hPSD : B.PosSemidef := by
    rw [hB.posSemidef_iff_eigenvalues_nonneg]
    intro j
    change 0≤hB.eigenvalues j
    by_contra hneg
    have hmu : hB.eigenvalues j<0 := lt_of_not_ge hneg
    let v : Perm n→ℂ := ⇑(hB.eigenvectorBasis j)
    have hvne : v≠0 := by
      intro h
      have hh : hB.eigenvectorBasis j=0 := by ext p; exact congrFun h p
      have hn := hB.eigenvectorBasis.orthonormal.norm_eq_one j
      rw [hh,norm_zero] at hn
      norm_num at hn
    have hev := hB.mulVec_eigenvectorBasis j
    change B*ᵥv=(hB.eigenvalues j)•v at hev
    have hm := hsum v
    rw [hev] at hm
    change (∑ p,((hB.eigenvalues j:ℝ):ℂ)*v p)=0 at hm
    rw [←mul_sum] at hm
    have hmuC : ((hB.eigenvalues j:ℝ):ℂ)≠0 := by exact_mod_cast ne_of_lt hmu
    have hvmean : (∑ p,v p)=0 := (mul_eq_zero.mp hm).resolve_left hmuC
    have hC : permConstant n*ᵥv=0 := by
      rw [permConstant_mulVec,hvmean]
      funext p
      simp
    have hAv : A*ᵥv=unsignedLap v := by unfold A; rw [sectorMatrix_mulVec,sector_zero_unsigned]
    unfold B at hev
    rw [Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,hC,add_zero,hAv] at hev
    have hEigen : unsignedLap v=fun p=>((hB.eigenvalues j+1:ℝ):ℂ)*v p := by
      funext p
      have hp := congrFun hev p
      change unsignedLap v p-v p=((hB.eigenvalues j:ℝ):ℂ)*v p at hp
      push_cast
      linear_combination hp
    have := he (hB.eigenvalues j+1) v hvne hvmean hEigen
    linarith
  intro u hu
  have hC : permConstant n*ᵥu=0 := by rw [permConstant_mulVec,hu]; funext p; simp
  have hAv : A*ᵥu=unsignedLap u := by unfold A; rw [sectorMatrix_mulVec,sector_zero_unsigned]
  have hh := hPSD.re_dotProduct_nonneg u
  change 0≤(star u⬝ᵥ(B*ᵥu)).re at hh
  unfold B at hh
  rw [Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,hC,add_zero,hAv] at hh
  change 0≤(∑ p,conj (u p)*(unsignedLap u p-u p)).re at hh
  simp_rw [mul_sub,sum_sub_distrib,Complex.sub_re] at hh
  rw [unsignedEnergy_eq (m:=2)]
  unfold posEnergy posNorm posInner
  rw [sector_zero_unsigned]
  linarith

theorem unsignedPull_intertwine (x:Fin n) (v:Fin n→ℂ) :
    unsignedLap (naturalPull x v)=naturalPull x (naturalMat 1 v) := by
  funext p
  rw [←sector_zero_unsigned (m:=2)]
  have hs : singleCharge x (0:ZMod 2)=0 := by funext i; simp [singleCharge]
  rw [←hs]
  unfold naturalPull
  rw [onePos_intertwine x (0:ZMod 2) (fun p=>v p.rev),root_zero]
  simpa only [Complex.one_re,Fin.rev_rev] using revOnePos_natural 1 v (p x).rev

theorem tailPermMean_inner (x:Fin (n+1)) (u:Perm (n+1)→ℂ) :
    tailPermMean x u=posInner (naturalPull x atZero) u := by
  classical
  unfold tailPermMean
  have h : (∑ p:TailPerm x,u p.1)=∑ p:Perm (n+1),if p x=Fin.last n then u p else 0 := by
    rw [←sum_filter]
    exact (Finset.sum_subtype (p:=fun p:Perm (n+1)=>p x=Fin.last n)
      (univ.filter (fun p:Perm (n+1)=>p x=Fin.last n)) (by intro p; simp) u).symm
  rw [h]
  unfold posInner naturalPull atZero
  apply sum_congr rfl
  intro p hp
  have hr : (p x).rev.val=0 ↔ p x=Fin.last n := by
    rw [Fin.val_rev]
    constructor
    · intro h
      apply Fin.ext
      have := (p x).isLt
      change (p x).val=n
      omega
    · intro h
      rw [h]
      simp
  by_cases he:p x=Fin.last n
  · rw [ite_eq_left he,ite_eq_left (hr.mpr he)]
    simp
  · rw [ite_eq_right he,ite_eq_right (fun hz=>he (hr.mp hz))]
    simp

end
end Pancake


namespace Pancake
open scoped BigOperators ComplexConjugate
open Finset Complex
noncomputable section
variable {n : ℕ}

theorem unsigned_shift_orth (x:Fin (n+1)) (u:Perm (n+1)→ℂ) (lam:ℝ)
    (hl:lam<1) (hu:(∑ p,u p)=0)
    (he:unsignedLap u=fun p=>(lam:ℂ)*u p) :
    posInner (naturalPull x atZero) u=0 := by
  let c : ℂ := ((n+1:ℕ):ℂ)⁻¹
  let target : Fin (n+1)→ℂ := fun i=>atZero i-c
  have hsum0 : (∑ i:Fin (n+1),atZero i)=1 := by
    unfold atZero
    have hf : ∀ i:Fin (n+1),i.val=0 ↔ i=0 := by
      intro i
      constructor
      · intro hi; apply Fin.ext; exact hi
      · intro hi; rw [hi]; rfl
    simp_rw [hf,sum_ite_eq',mem_univ,ite_true]
  have htar : ∑ i,target i=0 := by
    unfold target
    rw [sum_sub_distrib,hsum0,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold c
    rw [mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n),sub_self]
  obtain ⟨v,_,hv⟩ := natural_unsigned_shift_surjective hl target htar
  have hvfun : target=(fun i=>naturalMat 1 v i-(lam:ℂ)*v i) := funext (fun i=>(hv i).symm)
  have hshift : naturalPull x target=fun p=>unsignedLap (naturalPull x v) p-(lam:ℂ)*naturalPull x v p := by
    rw [hvfun,unsignedPull_intertwine]
    rfl
  have h0 : posInner (naturalPull x target) u=0 := by
    rw [hshift,posInner_sub_left,posInner_real_left,←sector_zero_unsigned (m:=2),
      sectorInner_symm,sector_zero_unsigned,he,posInner_real_right,sub_self]
  have htargetPull : naturalPull x target=fun p=>naturalPull x atZero p-c := rfl
  rw [htargetPull,posInner_sub_left] at h0
  have hc : posInner (fun _ : Perm (n+1)=>c) u=0 := by
    unfold posInner
    rw [←mul_sum,hu,mul_zero]
  rwa [hc,sub_zero] at h0

theorem unsigned_gap_all (n:ℕ) :
    ∀ u:Perm n→ℂ,(∑ p,u p)=0→posNorm u≤unsignedEnergy u := by
  induction n with
  | zero =>
      intro u hu
      have hv : u=0 := by
        funext p
        have hsum : (∑ q:Perm 0,u q)=u p := by
          exact Fintype.sum_eq_single p (fun q hq=>False.elim (hq (Subsingleton.elim q p)))
        rwa [hsum] at hu
      subst u
      simp [posNorm,posInner,unsignedEnergy,unsignedEdge]
  | succ n ih =>
      apply unsigned_bound_of_eigen
      intro lam u hu hmean he
      by_contra hbad
      have hl : lam<1:=lt_of_not_ge hbad
      have htail : ∀ x:Fin (n+1),tailPermMean x u=0 := by
        intro x
        rw [tailPermMean_inner]
        exact unsigned_shift_orth x u lam hl hmean he
      have h := unsigned_tail_amplification u ih htail
      rw [unsignedEnergy_eq (m:=2),posEnergy_eigen _ _ lam (by rw [sector_zero_unsigned]; exact he)] at h
      have hn := posNorm_pos hu
      nlinarith

end
end Pancake
