module

public import PancakePairProjection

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
open scoped BigOperators ComplexConjugate ComplexOrder Matrix
open Finset Complex Matrix
noncomputable section
variable {n:ℕ}

def naturalMatrix (n:ℕ) (c:ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  natD n-(c:ℂ)•natH n

theorem naturalMatrix_hermitian (n:ℕ) (c:ℝ) : (naturalMatrix n c).IsHermitian := by
  have hc:IsSelfAdjoint (c:ℂ):=by change conj (c:ℂ)=(c:ℂ);simp
  exact (natD_hermitian n).sub ((natH_hermitian n).smul hc)

theorem naturalMatrix_mulVec (c:ℝ) (v:Fin n→ℂ) :
    naturalMatrix n c *ᵥ v=naturalMat c v := by
  funext i
  unfold naturalMatrix naturalMat
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec]
  simp [natD,natH,Matrix.diagonal,Matrix.mulVec,dotProduct,Finset.sum_ite]

def naturalBeta (n:ℕ) (c:ℝ) : ℝ :=
  minEig (naturalMatrix n c) (naturalMatrix_hermitian n c)

theorem naturalBeta_lower (c:ℝ) (v:Fin n→ℂ) :
    naturalBeta n c*naturalNorm v≤naturalEnergy c v := by
  unfold naturalEnergy
  rw [←naturalMatrix_mulVec]
  exact minEig_form_lower _ _ _

theorem naturalBeta_eigen (c:ℝ) (hn:0<n) :
    ∃v:Fin n→ℂ,v≠0∧naturalMat c v=fun i=>(naturalBeta n c:ℂ)*v i := by
  obtain ⟨j,hj⟩:=minEig_attains hn (naturalMatrix n c) (naturalMatrix_hermitian n c)
  let v:Fin n→ℂ:=⇑((naturalMatrix_hermitian n c).eigenvectorBasis j)
  have hv:v≠0:=by
    intro h
    have he:(naturalMatrix_hermitian n c).eigenvectorBasis j=0:=by ext i;exact congrFun h i
    have hN:=(naturalMatrix_hermitian n c).eigenvectorBasis.orthonormal.norm_eq_one j
    rw [he,norm_zero] at hN
    norm_num at hN
  refine ⟨v,hv,?_⟩
  rw [←naturalMatrix_mulVec]
  have he:=(naturalMatrix_hermitian n c).mulVec_eigenvectorBasis j
  change naturalMatrix n c*ᵥv=(_ :ℝ)•v at he
  rw [hj] at he
  exact he

theorem naturalNorm_pos {v:Fin n→ℂ} (hv:v≠0) : 0<naturalNorm v := by
  rw [naturalNorm_eq_norm_sq]
  obtain ⟨i,hi⟩:∃i,v i≠0:=by
    by_contra h
    push Not at h
    exact hv (funext h)
  exact sum_pos' (fun _ _=>sq_nonneg _) ⟨i,mem_univ i,sq_pos_of_pos (norm_pos_iff.mpr hi)⟩

theorem naturalEnergy_eigen (c:ℝ) (v:Fin n→ℂ) (t:ℝ)
    (he:naturalMat c v=fun i=>(t:ℂ)*v i) :
    naturalEnergy c v=t*naturalNorm v := by
  unfold naturalEnergy naturalNorm
  rw [he]
  have h:(∑ i:Fin n,conj (v i)*((t:ℂ)*v i))=(t:ℂ)*∑ i:Fin n,conj (v i)*v i:=by
    rw [mul_sum]
    apply sum_congr rfl
    intros
    ring
  rw [h,Complex.mul_re]
  simp

theorem naturalBeta_bound_of_form (c t:ℝ) (hn:0<n)
    (h:∀ v:Fin n→ℂ,t*naturalNorm v≤naturalEnergy c v) :
    t≤naturalBeta n c := by
  obtain ⟨v,hv,he⟩:=naturalBeta_eigen c hn
  have h0:=h v
  rw [naturalEnergy_eigen c v _ he] at h0
  by_contra hb
  have hh:=mul_lt_mul_of_pos_right (lt_of_not_ge hb) (naturalNorm_pos hv)
  linarith

theorem naturalBeta_le_trial (c:ℝ) (v:Fin n→ℂ) (hv:v≠0) :
    naturalBeta n c≤naturalEnergy c v/naturalNorm v :=
  (le_div_iff₀ (naturalNorm_pos hv)).mpr (naturalBeta_lower c v)

theorem naturalBeta_neg_one (n:ℕ) : naturalBeta n (-1)=beta2 n := by
  unfold naturalBeta beta2
  have he:naturalMatrix n (-1)=natA n:=by
    unfold naturalMatrix natA
    simp
  congr 1

end
end Pancake

namespace Pancake
open scoped BigOperators ComplexConjugate Matrix
open Finset Complex Matrix
noncomputable section
variable {n:ℕ}

theorem natural_general_shift {c lam:ℝ} (h:lam<naturalBeta n c) :
    Function.Surjective (fun v:Fin n→ℂ=>fun i=>naturalMat c v i-(lam:ℂ)*v i) := by
  let T:Matrix (Fin n) (Fin n) ℂ:=naturalMatrix n c-(lam:ℂ)•1
  have ht:T.mulVec=(fun v:Fin n→ℂ=>fun i=>naturalMat c v i-(lam:ℂ)*v i):=by
    funext v i
    rw [←naturalMatrix_mulVec]
    change ((naturalMatrix n c-(lam:ℂ)•(1:Matrix (Fin n) (Fin n) ℂ))*ᵥv) i=_
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
    rfl
  rw [←ht,←Matrix.coe_mulVecLin]
  apply LinearMap.injective_iff_surjective.mp
  rw [←LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
  intro v hv
  have hv0:T.mulVec v=0:=LinearMap.mem_ker.mp hv
  have he:naturalMat c v=fun i=>(lam:ℂ)*v i:=by
    funext i
    have hh:=congrFun hv0 i
    rw [ht] at hh
    exact sub_eq_zero.mp hh
  have hl:=naturalBeta_lower c v
  rw [naturalEnergy_eigen c v lam he] at hl
  have hn:=naturalNorm_nonnegative v
  have hz:naturalNorm v=0:=by nlinarith
  exact (naturalNorm_zero_iff v).mp hz

theorem naturalEnergy_affine (c d t:ℝ) (v:Fin n→ℂ) :
    naturalEnergy (t*c+(1-t)*d) v=t*naturalEnergy c v+(1-t)*naturalEnergy d v := by
  have h i : naturalMat (t*c+(1-t)*d) v i =
      (t:ℂ)*naturalMat c v i+((1-t:ℝ):ℂ)*naturalMat d v i := by
    unfold naturalMat
    push_cast
    ring
  unfold naturalEnergy
  have hs : (∑ i:Fin n,conj (v i)*naturalMat (t*c+(1-t)*d) v i)=
      (t:ℂ)*(∑ i:Fin n,conj (v i)*naturalMat c v i)+((1-t:ℝ):ℂ)*(∑ i:Fin n,conj (v i)*naturalMat d v i) := by
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [h]
    ring
  rw [hs,Complex.add_re,Complex.mul_re,Complex.mul_re]
  simp

theorem naturalBeta_endpoint_lower (c d t:ℝ) (hn:0<n) (h0:0≤t) (h1:t≤1) :
    min (naturalBeta n c) (naturalBeta n d)≤naturalBeta n (t*c+(1-t)*d) := by
  apply naturalBeta_bound_of_form _ _ hn
  intro v
  rw [naturalEnergy_affine]
  have hN:=naturalNorm_nonnegative v
  have hc: min (naturalBeta n c) (naturalBeta n d)*naturalNorm v≤naturalEnergy c v:=
    le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hN) (naturalBeta_lower c v)
  have hd: min (naturalBeta n c) (naturalBeta n d)*naturalNorm v≤naturalEnergy d v:=
    le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hN) (naturalBeta_lower d v)
  nlinarith [mul_le_mul_of_nonneg_left hc h0,mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr h1)]

end
end Pancake

namespace Pancake
open scoped BigOperators ComplexConjugate
open Finset Complex
noncomputable section
variable {n:ℕ}

def twoTrial (t:ℝ) (i:Fin n) : ℂ :=
  if i.val=0 then 1 else if i.val=n-1 then (t:ℂ) else 0

theorem sum_twoEndpoints {R:Type*} [AddCommMonoid R] (hn:2≤n) (f:Fin n→R)
    (hf:∀i:Fin n,i.val≠0→i.val≠n-1→f i=0) :
    (∑ i:Fin n,f i)=f ⟨0,by omega⟩+f ⟨n-1,by omega⟩ := by
  let i0:Fin n:=⟨0,by omega⟩
  let iz:Fin n:=⟨n-1,by omega⟩
  have hne:i0≠iz:=by intro h;have he:=congrArg Fin.val h;dsimp[i0,iz] at he;omega
  have hs : (∑ i:Fin n,f i)=∑ i ∈ ({i0,iz}:Finset (Fin n)),f i := by
    symm
    apply sum_subset (subset_univ _)
    intro i hi hnot
    simp only [mem_insert,mem_singleton,not_or] at hnot
    apply hf i
    · intro h;exact hnot.1 (Fin.ext h)
    · intro h;exact hnot.2 (Fin.ext h)
  rw [hs,sum_pair hne]

theorem twoTrial_norm (hn:2≤n) (t:ℝ) :
    naturalNorm (twoTrial (n:=n) t)=1+t^2 := by
  rw [naturalNorm_eq_norm_sq,sum_twoEndpoints hn _ (by
    intro i h0 hz; simp [twoTrial,h0,hz])]
  have h0:(⟨0,by omega⟩:Fin n).val=0:=rfl
  have hz:(⟨n-1,by omega⟩:Fin n).val=n-1:=rfl
  simp [twoTrial,h0,hz,show n-1≠0 by omega]

theorem twoTrial_energy (hn:2≤n) (c t:ℝ) :
    naturalEnergy c (twoTrial (n:=n) t)=1+((n:ℝ)-c)*t^2-2*c*t := by
  unfold naturalEnergy
  rw [sum_twoEndpoints hn _ (by
    intro i h0 hz; simp [twoTrial,h0,hz])]
  let i0:Fin n:=⟨0,by omega⟩
  let iz:Fin n:=⟨n-1,by omega⟩
  have h0:i0.val=0:=rfl
  have hz:iz.val=n-1:=rfl
  have tv0:twoTrial t i0=1:=by simp [twoTrial,h0]
  have tvz:twoTrial t iz=(t:ℂ):=by simp [twoTrial,hz,show n-1≠0 by omega]
  have hsum0:(∑ j:Fin n,if n-1 ≤ i0.val+j.val then twoTrial t j else 0)=(t:ℂ):=by
    have h : ∀j:Fin n,n-1 ≤ i0.val+j.val↔j=iz:=by
      intro j
      rw [h0,zero_add]
      constructor
      · intro he;apply Fin.ext;rw[hz];have:=j.isLt;omega
      · intro he;subst j;rw[hz]
    simp_rw [h,sum_ite_eq',mem_univ,ite_true,tvz]
  have hsumz:(∑ j:Fin n,if n-1 ≤ iz.val+j.val then twoTrial t j else 0)=1+(t:ℂ):=by
    have he:∀j:Fin n,n-1 ≤ iz.val+j.val:=by intro j;rw[hz];omega
    simp_rw [ite_eq_left (he _)]
    rw [sum_twoEndpoints hn _ (by intro j h0 hz; simp[twoTrial,h0,hz])]
    exact congrArg₂ (·+·) tv0 tvz
  change (conj (twoTrial t i0)*naturalMat c (twoTrial t) i0+
    conj (twoTrial t iz)*naturalMat c (twoTrial t) iz).re=_
  unfold naturalMat
  rw [tv0,tvz,h0,hz,hsum0,hsumz]
  have hn' : n-1+1=n:=by omega
  rw [hn']
  simp [Complex.add_re,Complex.mul_re,Complex.sub_re,Complex.mul_im,Complex.sub_im]
  ring

theorem naturalBeta_upper3 (hn:2≤n) :
    naturalBeta n (-1/2)<1-1/(4*(n:ℝ)) := by
  let t:ℝ:= -1/(2*(n:ℝ))
  let v:Fin n→ℂ:=twoTrial t
  have hv:v≠0:=by
    intro h
    have he:=congrFun h (⟨0,by omega⟩:Fin n)
    simp [v,twoTrial] at he
  have hN:=twoTrial_norm hn t
  have hE:=twoTrial_energy hn (-1/2) t
  have hL:=naturalBeta_le_trial (-1/2) v hv
  apply lt_of_le_of_lt hL
  apply (div_lt_iff₀ (naturalNorm_pos hv)).mpr
  change naturalEnergy (-1/2) (twoTrial t)<(1-1/(4*(n:ℝ)))*naturalNorm (twoTrial t)
  rw [hE,hN]
  dsimp[t]
  have hp:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  field_simp
  have h2:(2:ℝ)≤n:=by exact_mod_cast hn
  nlinarith

end
end Pancake
