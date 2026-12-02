module

public import NaturalRatio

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
open scoped BigOperators ComplexConjugate ComplexOrder
open Finset Matrix Complex
noncomputable section
set_option maxHeartbeats 1200000

def realUnsigned {n:ℕ}(x:Fin n→ℝ):ℝ :=
  ∑ i:Fin n,((i.val+ 1:ℝ)*x i^2-x i*thresholdSum x i)

theorem naturalUnsigned_parts {n:ℕ}(v:Fin n→ℂ):
    naturalEnergy 1 v=realUnsigned (fun i=>(v i).re)+ realUnsigned (fun i=>(v i).im):=by
  unfold naturalEnergy naturalMat realUnsigned thresholdSum
  rw [←sum_add_distrib,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_one,one_mul,Complex.sub_re,Complex.sub_im,
    Complex.re_sum,Complex.im_sum,apply_ite,
    Complex.zero_re,Complex.zero_im,Nat.cast_add,Nat.cast_one]
  simp only [Complex.add_re,Complex.one_re,Complex.natCast_re]
  ring

theorem unsigned_pair_energy {n:ℕ}(x:Fin n→ℝ):
    realUnsigned x=(1/2:ℝ)*∑i:Fin n,∑j:Fin n,if n-1≤ i.val+ j.val then (x i-x j)^2 else 0:=by
  have h1:∑i:Fin n,∑j:Fin n,(if n-1≤ i.val+ j.val then x i^2 else 0)=realWeight x:=by
    unfold realWeight
    apply sum_congr rfl
    intro i _
    exact threshold_const i (x i^2)
  have h2:∑i:Fin n,∑j:Fin n,(if n-1≤ i.val+ j.val then x j^2 else 0)=realWeight x:=by
    rw [sum_comm]
    simpa [Nat.add_comm] using h1
  have h3:∑i:Fin n,∑j:Fin n,(if n-1≤ i.val+ j.val then 2*x i*x j else 0)=
      2*∑i:Fin n,x i*thresholdSum x i:=by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    unfold thresholdSum
    rw [←mul_assoc,mul_sum]
    apply sum_congr rfl
    intro j _
    split_ifs <;> ring
  have hf:∑i:Fin n,∑j:Fin n,(if n-1≤ i.val+ j.val then (x i-x j)^2 else 0)=
      (∑i:Fin n,∑j:Fin n,(if n-1≤ i.val+ j.val then x i^2 else 0))+
      (∑i:Fin n,∑j:Fin n,(if n-1≤ i.val+ j.val then x j^2 else 0))-
      (∑i:Fin n,∑j:Fin n,(if n-1≤ i.val+ j.val then 2*x i*x j else 0)):=by
    rw [←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    split_ifs <;> ring
  rw [hf,h1,h2,h3]
  unfold realUnsigned realWeight
  rw [sum_sub_distrib]
  ring

theorem unsigned_star_energy {n:ℕ}(hn:0< n)(x:Fin n→ℝ):
    ∑i:Fin n,(x i-x ⟨n-1,by omega⟩)^2≤ realUnsigned x:=by
  let b:Fin n:=⟨n-1,by omega⟩
  let f:Fin n→Fin n→ℝ := fun i j=>if n-1≤ i.val+ j.val then (x i-x j)^2 else 0
  let g:Fin n→ℝ := fun i=>(x i-x b)^2
  have hf:∀ i j,0≤ f i j:=by intro i j;unfold f;split_ifs <;> positivity
  have hfb(i:Fin n):f i b=g i:=by
    unfold f g
    rw [ite_eq_left (by dsimp [b];omega)]
  have hbf:∑ j,f b j=∑j,g j:=by
    apply sum_congr rfl
    intro j _
    unfold f g
    rw [ite_eq_left (by dsimp [b];omega)]
    ring
  have hrow(i:Fin n):g i≤∑j,f i j:=by
    rw [←hfb i]
    exact single_le_sum (fun j _=>hf i j) (mem_univ b)
  have hs:(∑i∈univ.erase b,g i)≤∑i∈univ.erase b,∑j,f i j:=
    sum_le_sum (fun i _=>hrow i)
  have hg0:g b=0:=by simp [g]
  have hgs:∑i∈univ.erase b,g i=∑i,g i:=by
    have hh:=sum_erase_add (univ:Finset (Fin n)) g (mem_univ b)
    rwa [hg0,add_zero] at hh
  rw [hgs] at hs
  have hfs:=sum_erase_add (univ:Finset (Fin n)) (fun i=>∑j,f i j) (mem_univ b)
  rw [hbf] at hfs
  rw [unsigned_pair_energy]
  change (∑i,g i)≤(1/2:ℝ)*∑i,∑j,f i j
  linarith

theorem real_unsigned_gap {n:ℕ}(x:Fin n→ℝ)(hm:∑i,x i=0):
    realNorm x≤ realUnsigned x:=by
  by_cases hn:0< n
  · let b:Fin n:=⟨n-1,by omega⟩
    have hs:=unsigned_star_energy hn x
    have hsum:∑i:Fin n,(x i-x b)^2=realNorm x+(n:ℝ)*(x b)^2:=by
      have hh:∑i:Fin n,(x i-x b)^2=
          ∑i:Fin n,x i^2 - 2*x b*∑i:Fin n,x i + (n:ℝ)*(x b)^2:=by
        rw [mul_sum,←sum_sub_distrib]
        have hc:∑_i:Fin n,(x b)^2=(n:ℝ)*(x b)^2:=by simp
        rw [←hc,←sum_add_distrib]
        apply sum_congr rfl
        intro i _
        ring
      rw [hh,hm,mul_zero,sub_zero]
      rfl
    change ∑i:Fin n,(x i-x b)^2≤ realUnsigned x at hs
    rw [hsum] at hs
    have hh:0≤(n:ℝ)*(x b)^2:=by positivity
    linarith
  · have hnzero:n=0:=by omega
    subst n
    simp [realNorm,realUnsigned]

theorem natural_unsigned_gap {n:ℕ}(v:Fin n→ℂ)(hm:∑i,v i=0):
    naturalNorm v≤ naturalEnergy 1 v:=by
  have hr:∑i:Fin n,(v i).re=0:=by
    have h:=congrArg Complex.re hm
    simpa only [Complex.re_sum,Complex.zero_re] using h
  have hi:∑i:Fin n,(v i).im=0:=by
    have h:=congrArg Complex.im hm
    simpa only [Complex.im_sum,Complex.zero_im] using h
  rw [naturalNorm_parts,naturalUnsigned_parts]
  exact add_le_add (real_unsigned_gap _ hr) (real_unsigned_gap _ hi)

theorem threshold_total_complex {n:ℕ}(v:Fin n→ℂ):
    ∑i:Fin n,∑j:Fin n,(if n-1≤ i.val+ j.val then v j else 0)=
      ∑j:Fin n,((j.val+ 1:ℕ):ℂ)*v j:=by
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have hn:0< n:=by have h:=j.isLt;omega
  let k:Fin n:=⟨0,hn⟩
  have hh:=tail_hockey j k
  simp only [k,Nat.choose_zero_right,Nat.cast_one,Nat.zero_add,Nat.choose_one_right] at hh
  rw [←hh,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases h:n-1≤ j.val+ i.val
  · have h':n-1≤ i.val+ j.val:=by omega
    simp [h,h']
  · have h':¬n-1≤ i.val+ j.val:=by omega
    simp [h,h']

theorem natural_unsigned_sum {n:ℕ}(v:Fin n→ℂ):∑i,naturalMat 1 v i=0:=by
  unfold naturalMat
  simp only [Complex.ofReal_one,one_mul,sum_sub_distrib]
  rw [threshold_total_complex,sub_self]

theorem naturalMat_one {n:ℕ}(v:Fin n→ℂ):
    naturalMat 1 v=(natD n-natH n)*ᵥv:=by
  funext i
  unfold naturalMat
  rw [Matrix.sub_mulVec]
  simp [natD,natH,Matrix.diagonal,Matrix.mulVec,dotProduct,Finset.sum_ite]

def meanZeroSpace (n:ℕ):Submodule ℂ (Fin n→ℂ) where
  carrier:={v|∑i,v i=0}
  zero_mem':=by simp
  add_mem':=by
    intro a b ha hb
    change ∑i,(a i+b i)=0
    rw [sum_add_distrib,ha,hb,add_zero]
  smul_mem':=by
    intro c a ha
    change ∑i,c*a i=0
    rw [←mul_sum,ha,mul_zero]

def unsignedShift (n:ℕ)(lam:ℝ):(meanZeroSpace n)→ₗ[ℂ](meanZeroSpace n) where
  toFun v:=⟨fun i=>naturalMat 1 v.val i-(lam:ℂ)*v.val i,by
    change ∑i,(naturalMat 1 v.val i-(lam:ℂ)*v.val i)=0
    rw [sum_sub_distrib,natural_unsigned_sum,←mul_sum]
    have h:∑i,v.val i=0:=v.property
    rw [h,mul_zero,sub_zero]⟩
  map_add' a b:=by
    apply Subtype.ext
    funext i
    simp only [Submodule.coe_add,naturalMat_one,Matrix.mulVec_add,Pi.add_apply,mul_add]
    ring
  map_smul' c a:=by
    apply Subtype.ext
    funext i
    simp only [Submodule.coe_smul,naturalMat_one,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

theorem natural_unsigned_shift_surjective {n:ℕ}{lam:ℝ}(hl:lam< 1)
    (y:Fin n→ℂ)(hy:∑i,y i=0):
    ∃v:Fin n→ℂ,(∑i,v i=0)∧∀i,naturalMat 1 v i-(lam:ℂ)*v i=y i:=by
  have hins:Function.Injective (unsignedShift n lam):=by
    rw [←LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    intro v hv
    have hz:unsignedShift n lam v=0:=LinearMap.mem_ker.mp hv
    have he:naturalMat 1 v.val=fun i=>(lam:ℂ)*v.val i:=by
      funext i
      have h:=congrFun (congrArg Subtype.val hz) i
      exact sub_eq_zero.mp h
    have hE:naturalEnergy 1 v.val=lam*naturalNorm v.val:=by
      unfold naturalEnergy naturalNorm
      rw [he]
      have h:(∑i:Fin n,conj (v.val i)*((lam:ℂ)*v.val i))=
          (lam:ℂ)*(∑i:Fin n,conj (v.val i)*v.val i):=by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        ring
      rw [h,Complex.mul_re]
      simp
    have hgap:=natural_unsigned_gap v.val v.property
    rw [hE] at hgap
    have hnon:=naturalNorm_nonnegative v.val
    have hnorm:naturalNorm v.val=0:=by nlinarith
    apply Subtype.ext
    exact (naturalNorm_zero_iff _).mp hnorm
  obtain ⟨v,hv⟩:=LinearMap.injective_iff_surjective.mp hins ⟨y,hy⟩
  exact ⟨v.val,v.property,fun i=>congrFun (congrArg Subtype.val hv) i⟩

#print axioms natural_unsigned_gap
#print axioms natural_unsigned_shift_surjective
end
end Pancake
