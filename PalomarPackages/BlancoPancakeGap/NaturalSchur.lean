module

public import NaturalScalar
public import NaturalShift

@[expose] public section

-- These six options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Pancake
open scoped BigOperators ComplexConjugate ComplexOrder
open Finset Matrix Complex
noncomputable section
set_option maxHeartbeats 1500000

theorem naturalNorm_parts {n:ℕ}(v:Fin n→ℂ):
    naturalNorm v=realNorm (fun i=>(v i).re)+ realNorm (fun i=>(v i).im):=by
  unfold naturalNorm realNorm
  rw [←sum_add_distrib,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem naturalEnergy_parts {n:ℕ}(v:Fin n→ℂ):
    naturalEnergy (-1) v=realEnergy (fun i=>(v i).re)+ realEnergy (fun i=>(v i).im):=by
  unfold naturalEnergy naturalMat realEnergy thresholdSum
  rw [←sum_add_distrib,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.natCast_re,Complex.natCast_im,Complex.ofReal_neg,Complex.ofReal_one,
    neg_mul,sub_neg_eq_add,Complex.add_re,Complex.add_im,zero_add,
    Complex.re_sum,Complex.im_sum,apply_ite,Complex.zero_re,Complex.zero_im,Nat.cast_add,Nat.cast_one]
  simp only [Complex.one_re,Complex.one_im,zero_mul,sub_zero]
  ring

theorem beta2_of_real_lower {n:ℕ}(hn:0< n)(a:ℝ)
    (h:∀ x:Fin n→ℝ,a*realNorm x≤ realEnergy x):a≤ beta2 n:=by
  obtain ⟨v,hN,hE⟩:=beta2_attains hn
  rw [naturalNorm_parts] at hN
  rw [naturalEnergy_parts] at hE
  have h1:=h (fun i=>(v i).re)
  have h2:=h (fun i=>(v i).im)
  have hsum:=add_le_add h1 h2
  rw [←mul_add,hN,hE,mul_one] at hsum
  exact hsum

def midIdx {l:ℕ}(i:Fin l):Fin (l+ 2):=i.castSucc.succ
def midSlice {l:ℕ}(x:Fin (l+ 2)→ℝ):Fin l→ℝ:=fun i=>x (midIdx i)
def leftVal {l:ℕ}(x:Fin (l+ 2)→ℝ):ℝ:=x 0
def rightVal {l:ℕ}(x:Fin (l+ 2)→ℝ):ℝ:=x (Fin.last (l+ 1))

theorem sum_mid_left_right {l:ℕ}{R:Type*}[AddCommMonoid R](f:Fin (l+ 2)→R):
    ∑ i,f i=f 0+(∑ i:Fin l,f (midIdx i))+ f (Fin.last (l+ 1)):=by
  rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc]
  change f 0+((∑ i:Fin l,f (midIdx i))+ f (Fin.last (l+ 1)))=_
  rw [add_assoc]

theorem threshold_left {l:ℕ}(x:Fin (l+ 2)→ℝ):
    thresholdSum x 0=rightVal x:=by
  unfold thresholdSum rightVal
  rw [sum_eq_single (Fin.last (l+ 1))]
  · simp [Fin.val_last]
  · intro j _ hj
    have h:¬l+ 2-1≤(0:Fin (l+ 2)).val+ j.val:=by
      intro hh
      apply hj
      apply Fin.ext
      simp only [Fin.val_last] at *
      have hi:=j.isLt
      have h0:(0:Fin (l+ 2)).val=0:=rfl
      omega
    rw [ite_eq_right h]
  · simp

theorem threshold_right {l:ℕ}(x:Fin (l+ 2)→ℝ):
    thresholdSum x (Fin.last (l+ 1))=∑ i,x i:=by
  unfold thresholdSum
  apply sum_congr rfl
  intro i _
  rw [ite_eq_left (by simp [Fin.val_last])]

theorem threshold_mid {l:ℕ}(x:Fin (l+ 2)→ℝ)(i:Fin l):
    thresholdSum x (midIdx i)=thresholdSum (midSlice x) i+ rightVal x:=by
  unfold thresholdSum
  rw [sum_mid_left_right]
  have hi:=i.isLt
  have h0:¬l+ 2-1≤(midIdx i).val+(0:Fin (l+ 2)).val:=by simp [midIdx]
  have h1:l+ 2-1≤(midIdx i).val+(Fin.last (l+ 1)).val:=by simp [midIdx,Fin.val_last]
  rw [ite_eq_right h0,zero_add,ite_eq_left h1]
  unfold rightVal
  congr 1
  apply sum_congr rfl
  intro j _
  have hj:=j.isLt
  have he:l+ 2-1≤(midIdx i).val+(midIdx j).val↔l-1≤ i.val+ j.val:=by
    simp [midIdx]
    omega
  by_cases h:l-1≤ i.val+ j.val
  · rw [ite_eq_left h,ite_eq_left (he.mpr h)];rfl
  · rw [ite_eq_right h,ite_eq_right (fun hh=>h (he.mp hh))]

theorem norm_split {l:ℕ}(x:Fin (l+ 2)→ℝ):
    realNorm x=(leftVal x)^2+ realNorm (midSlice x)+(rightVal x)^2:=by
  unfold realNorm
  rw [sum_mid_left_right]
  rfl

theorem energy_split {l:ℕ}(x:Fin (l+ 2)→ℝ):
    realEnergy x=(leftVal x)^2+ 2*leftVal x*rightVal x+(l+ 3:ℝ)*(rightVal x)^2+
      realEnergy (midSlice x)+ realNorm (midSlice x)+ 2*rightVal x*∑ i:Fin l,midSlice x i:=by
  let a:=leftVal x
  let b:=rightVal x
  let y:=midSlice x
  have hmid:∑i:Fin l,((i.val+ 2:ℝ)*(y i)^2+ y i*(thresholdSum y i+ b))=
      realEnergy y+ realNorm y+ b*∑i,y i:=by
    unfold realEnergy realNorm
    rw [mul_sum,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  unfold realEnergy
  rw [sum_mid_left_right,threshold_left,threshold_right,sum_mid_left_right]
  simp_rw [threshold_mid]
  have hh:(∑i:Fin l,(((midIdx i).val+ 1:ℝ)*(x (midIdx i))^2+
      x (midIdx i)*(thresholdSum (midSlice x) i+ rightVal x)))=
      ∑i:Fin l,((i.val+ 2:ℝ)*(y i)^2+ y i*(thresholdSum y i+ b)):=by
    apply sum_congr rfl
    intro i _
    simp only [midIdx,Fin.val_succ,Fin.val_castSucc]
    change (((i.val+ 1:ℕ):ℝ) + 1)*(y i)^2+ y i*(thresholdSum y i+ b)=_
    push_cast
    ring
  rw [hh,hmid]
  simp only [Fin.val_zero,Nat.cast_zero,zero_add,one_mul,Fin.val_last,Nat.cast_add,Nat.cast_one]
  change a^2+ a*b+ (realEnergy y+ realNorm y+ b*∑i,y i)+
    ((l+ 1+ 1:ℝ)*b^2+ b*(a+(∑i:Fin l,y i)+ b)) = _
  change _=a^2+ 2*a*b+(l+ 3:ℝ)*b^2+ realEnergy y+
    realNorm y+ 2*b*∑i,y i
  ring

def dualS (l:ℕ):ℝ := 2*harmonic l-3*(l:ℝ)/(l+ 1:ℝ)

theorem real_lower_schur {l:ℕ}(hden:0<(l+ 2:ℝ)-dualS l)(x:Fin (l+ 2)→ℝ):
    (1-1/((l+ 2:ℝ)-dualS l))*realNorm x≤ realEnergy x:=by
  let e:ℝ:=1/((l+ 2:ℝ)-dualS l)
  have he:0< e:=one_div_pos.mpr hden
  let a:=leftVal x
  let b:=rightVal x
  let y:=midSlice x
  have hd:-(dualS l)*b^2≤ realEnergy y+ 2*b*∑i,y i:=realEnergy_dual_bound y b
  have hs:0≤ e*(a+ b/e)^2:=mul_nonneg he.le (sq_nonneg _)
  have hiden:e*((l+ 2:ℝ)-dualS l)=1:=by unfold e;field_simp
  have hq:0≤ e*a^2+ 2*a*b+((l+ 2:ℝ)+ e-dualS l)*b^2:=by
    have hh:e*(a+ b/e)^2+ e*b^2=e*a^2+ 2*a*b+((l+ 2:ℝ)+ e-dualS l)*b^2:=by
      have he':e≠0:=he.ne'
      field_simp
      linear_combination -b^2*hiden
    rw [←hh]
    positivity
  have hyn:0≤ realNorm y:=by unfold realNorm;positivity
  have heyn:0≤ e*realNorm y:=mul_nonneg he.le hyn
  rw [norm_split,energy_split]
  change (1-e)*(a^2+ realNorm y+ b^2)≤ a^2+ 2*a*b+(l+ 3:ℝ)*b^2+ realEnergy y+ realNorm y+ 2*b*∑i,y i
  nlinarith only [hd,hq,heyn]

theorem beta2_lower_schur {l:ℕ}(hden:0<(l+ 2:ℝ)-dualS l):
    1-1/((l+ 2:ℝ)-dualS l)≤ beta2 (l+ 2):=
  beta2_of_real_lower (by omega) _ (real_lower_schur hden)

#print axioms beta2_lower_schur
end
end Pancake
