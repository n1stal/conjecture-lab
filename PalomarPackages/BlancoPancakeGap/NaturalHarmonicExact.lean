module

public import PositiveEndpoint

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
open scoped BigOperators
open Finset
noncomputable section
set_option maxHeartbeats 2000000

def invVecNat (l i:ℕ):ℝ:=((l:ℝ)/(i:ℝ)+harmonic (l-i)-harmonic (i-1))/((l:ℝ)+1)
def invVec (l:ℕ)(i:Fin l):ℝ:=invVecNat l (i.val+1)
def exactS (l:ℕ):ℝ:=(l:ℝ)*harmonic l/((l:ℝ)+1)

theorem invVec_step {l i:ℕ}(hi:1≤ i)(hil:i< l):
    ((i:ℝ)+1)*invVecNat l (i+1)-(i:ℝ)*invVecNat l i+invVecNat l (l-i)=0:=by
  have h1:i-1+1=i:=by omega
  have h2:l-i-1+1=l-i:=by omega
  have hs1:=harmonic_succ (i-1)
  have hs2:=harmonic_succ (l-i-1)
  rw [h1] at hs1
  rw [h2] at hs2
  have hs1' : harmonic i=harmonic (i-1)+1/(i:ℝ):=by
    convert hs1 using 2; try omega
    rw [Nat.cast_sub (by omega :1≤ i),Nat.cast_one]
    ring
  have hs2' : harmonic (l-i)=harmonic (l-i-1)+1/((l-i:ℕ):ℝ):=by
    convert hs2 using 2; try omega
    rw [Nat.cast_sub (by omega :1≤ l-i),Nat.cast_one]
    ring
  unfold invVecNat
  rw [show l-(i+1)=l-i-1 by omega,show i+1-1=i by omega,show l-(l-i)=i by omega]
  push_cast
  rw [hs2',hs1']
  have hI:0<(i:ℝ):=by positivity
  have hL:0<((l-i:ℕ):ℝ):=by exact_mod_cast (show 0< l-i by omega)
  have hcast:((l-i:ℕ):ℝ)=(l:ℝ)-(i:ℝ):=by rw [Nat.cast_sub hil.le]
  field_simp
  rw [hcast]
  ring

theorem invVec_first {l:ℕ}(hl:0< l):
    invVecNat l 1+tailNat l 1 (invVecNat l)=1:=by
  have he:tailNat l 1 (invVecNat l)=invVecNat l l:=by simp [tailNat,Nat.Ico_succ_singleton]
  rw [he]
  unfold invVecNat
  simp only [Nat.sub_self,Nat.cast_one,div_one,show 1-1=0 by omega]
  have h0:harmonic 0=0:=by simp [harmonic]
  rw [h0]
  have hL:0<(l:ℝ):=by positivity
  field_simp
  ring

theorem invVecNat_eq {l:ℕ}(hl:0< l):
    ∀i,1≤ i→i≤ l→(i:ℝ)*invVecNat l i+tailNat l i (invVecNat l)=1:=by
  intro i hi hil
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hi
  clear hi
  induction k with
  | zero => simpa using invVec_first hl
  | succ k ih =>
    let i:=1+k
    have hI:1≤ i:=by dsimp [i];omega
    have hL:i< l:=by dsimp[i];omega
    have hA:=ih (by omega)
    have hs:=invVec_step hI hL
    have ht:=tail_diff hL (invVecNat l)
    change ((i+1:ℕ):ℝ)*invVecNat l (i+1)+tailNat l (i+1) (invVecNat l)=1
    rw [Nat.cast_add,Nat.cast_one,ht]
    change (i:ℝ)*invVecNat l i+tailNat l i (invVecNat l)=1 at hA
    linarith

theorem oneIdx_invVec {l:ℕ}(j:ℕ)(hj:1≤ j)(hjl:j≤ l):oneIdx (invVec l) j=invVecNat l j:=by
  unfold oneIdx invVec
  rw [dite_eq_left ⟨hj,hjl⟩]
  congr 1
  change j-1+1=j
  omega

theorem invVec_equation {l:ℕ}(i:Fin l):
    (i.val+1:ℝ)*invVec l i+thresholdSum (invVec l) i=1:=by
  have hL:0< l:=by have :=i.isLt;omega
  have he:=invVecNat_eq hL (i.val+1) (by omega) (by have :=i.isLt;omega)
  rw [bound_tail_reindex]
  unfold invVec at *
  have h:tailNat l (i.val+1) (oneIdx (fun j:Fin l=>invVecNat l (j.val+1)))=tailNat l (i.val+1) (invVecNat l):=by
    unfold tailNat
    apply sum_congr rfl
    intro j hj
    obtain ⟨h1,h2⟩:=mem_Ico.mp hj
    have hi:=i.isLt
    exact oneIdx_invVec j (by omega) (by omega)
  rw [h]
  exact_mod_cast he

theorem invVec_sum (l:ℕ):∑i:Fin l,invVec l i=exactS l:=by
  unfold invVec invVecNat exactS
  rw [←sum_div]
  -- simplify the reflected harmonic sums before cancellation
  simp only [Nat.add_sub_cancel]
  have href:(∑i:Fin l,harmonic (l-(i.val+1)))=∑i:Fin l,harmonic i.val:=by
    calc
      _=∑i:Fin l,harmonic i.rev.val:=by
        apply sum_congr rfl
        intro i hi
        rw [Fin.val_rev]
      _=_:=Fintype.sum_equiv Fin.revPerm _ _ (by intro i;rfl)
  rw [sum_sub_distrib,sum_add_distrib,href,add_sub_cancel_right]
  rw [show (∑i:Fin l,(l:ℝ)/((i.val+1:ℕ):ℝ))=(l:ℝ)*harmonic l by
    unfold harmonic
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    push_cast
    ring]

theorem threshold_bilin_symm {l:ℕ}(x y:Fin l→ℝ):
    (∑i,x i*thresholdSum y i)=∑i,y i*thresholdSum x i:=by
  unfold thresholdSum
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [Nat.add_comm i.val j.val]
  split_ifs <;> ring

theorem threshold_add_scaled {l:ℕ}(x y:Fin l→ℝ)(b:ℝ)(i:Fin l):
    thresholdSum (fun j=>x j+b*y j) i=thresholdSum x i+b*thresholdSum y i:=by
  unfold thresholdSum
  rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  split_ifs <;> ring

theorem energy_exact_shift {l:ℕ}(x:Fin l→ℝ)(b:ℝ):
    realEnergy (fun i=>x i+b*invVec l i)=realEnergy x+2*b*∑i,x i+b^2*exactS l:=by
  let y:=invVec l
  have hY:realEnergy y=exactS l:=by
    unfold realEnergy
    rw [←invVec_sum l]
    apply sum_congr rfl
    intro i hi
    have h:=invVec_equation i
    change (i.val+1:ℝ)*y i+thresholdSum y i=1 at h
    linear_combination y i*h
  have hX:(∑i:Fin l,((i.val+1:ℝ)*x i*y i+x i*thresholdSum y i))=∑i,x i:=by
    apply sum_congr rfl
    intro i hi
    have h:=invVec_equation i
    change (i.val+1:ℝ)*y i+thresholdSum y i=1 at h
    linear_combination x i*h
  have hSym:=threshold_bilin_symm x y
  change realEnergy (fun i=>x i+b*y i)=_
  unfold realEnergy
  simp_rw [threshold_add_scaled]
  have hE:(∑i:Fin l,((i.val+1:ℝ)*(x i+b*y i)^2+(x i+b*y i)*(thresholdSum x i+b*thresholdSum y i)))=
      (∑i:Fin l,((i.val+1:ℝ)*x i^2+x i*thresholdSum x i))+
      2*b*(∑i:Fin l,((i.val+1:ℝ)*x i*y i+x i*thresholdSum y i))+
      b^2*(∑i:Fin l,((i.val+1:ℝ)*y i^2+y i*thresholdSum y i))+
      b*((∑i:Fin l,y i*thresholdSum x i)-(∑i:Fin l,x i*thresholdSum y i)):=by
    rw [mul_sub,mul_sum,mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    ring
  rw [hE,hX,←hSym,sub_self,mul_zero,add_zero]
  change _+_+b^2*realEnergy y=_
  rw [hY]

theorem realEnergy_dual_exact {l:ℕ}(x:Fin l→ℝ)(b:ℝ):
    -exactS l*b^2≤ realEnergy x+2*b*∑i,x i:=by
  have h:=real_half (fun i=>x i+b*invVec l i)
  have hnon:0≤ realWeight (fun i=>x i+b*invVec l i):=by unfold realWeight;positivity
  rw [energy_exact_shift] at h
  nlinarith

theorem exactS_nonneg (l:ℕ):0≤ exactS l:=by unfold exactS harmonic;positivity

theorem exactS_le_harmonic (l:ℕ):exactS l≤ harmonic l:=by
  unfold exactS
  apply (div_le_iff₀ (by positivity)).mpr
  have hh:0≤ harmonic l:=by unfold harmonic;positivity
  nlinarith

theorem real_lower_exact_schur {l:ℕ}(hden:0<(l+2:ℝ)-exactS l)(x:Fin (l+2)→ℝ):
    (1-1/((l+2:ℝ)-exactS l))*realNorm x≤ realEnergy x:=by
  let e:ℝ:=1/((l+2:ℝ)-exactS l)
  have he:0< e:=one_div_pos.mpr hden
  let a:=leftVal x
  let b:=rightVal x
  let y:=midSlice x
  have hd:-(exactS l)*b^2≤ realEnergy y+2*b*∑i,y i:=realEnergy_dual_exact y b
  have hs:0≤ e*(a+b/e)^2:=mul_nonneg he.le (sq_nonneg _)
  have hiden:e*((l+2:ℝ)-exactS l)=1:=by unfold e;field_simp
  have hq:0≤ e*a^2+2*a*b+((l+2:ℝ)+e-exactS l)*b^2:=by
    have hh:e*(a+b/e)^2+e*b^2=e*a^2+2*a*b+((l+2:ℝ)+e-exactS l)*b^2:=by
      have he':e≠0:=he.ne'
      field_simp
      linear_combination -b^2*hiden
    rw [←hh]
    positivity
  have hyn:0≤ realNorm y:=by unfold realNorm;positivity
  have heyn:0≤ e*realNorm y:=mul_nonneg he.le hyn
  rw [norm_split,energy_split]
  change (1-e)*(a^2+realNorm y+b^2)≤ a^2+2*a*b+(l+3:ℝ)*b^2+realEnergy y+realNorm y+2*b*∑i,y i
  nlinarith only [hd,hq,heyn]

theorem beta2_exact_schur {l:ℕ}(hden:0<(l+2:ℝ)-exactS l):
    1-1/((l+2:ℝ)-exactS l)≤ beta2 (l+2):=
  beta2_of_real_lower (by omega) _ (real_lower_exact_schur hden)

#print axioms beta2_exact_schur
end
end Pancake
