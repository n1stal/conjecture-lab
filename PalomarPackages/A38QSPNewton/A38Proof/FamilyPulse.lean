module
public import A38Proof.FamilyCoefficients
public import A38Proof.BlockPulse
public import A38Proof.Derivative

@[expose] public section
open scoped BigOperators
namespace A38
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
noncomputable section

def familyRot (r R j:ℕ) : M2 :=
  axisRot j (familyCoeff r R j/2)

theorem familyL_doubleC (R:ℕ) : familyL R=2*familyC R := by
  rw [familyC_eq]
  unfold familyL
  omega

theorem family_block_rot (r R:ℕ) (hR:0<R) (k:Fin (familyN r)) :
    desc (familyRot r R) (k.val*familyL R+1) (familyL R)=Rz (familyA r/2) := by
  rw [desc_shift]
  have hm:(k.val*familyL R)%4=0:=by
    rw [Nat.mul_mod,familyL_mod4,mul_zero,Nat.zero_mod]
  have hdc : desc (fun j=>familyRot r R (k.val*familyL R+j)) 1 (familyL R)=
      desc (fun j=>axisRot j (blockPulse R (familyC R) (familyA r) (rs r k) j/2)) 1 (familyL R) := by
    apply desc_congr
    intro j hj hlt
    unfold familyRot
    rw [axisRot_period (k.val*familyL R) j hm,familyCoeff_block r R k (by omega) (by omega)]
    rfl
  rw [hdc]
  rw [familyL_doubleC]
  exact block_pulse_eval R (familyC R) (familyA r) (rs r k) hR
    (rs_sign r k) (familyC_mod4 R) (familyC_pos R) (sideLimit_le_C R)

theorem family_prefix_rot (r R:ℕ) (hR:0<R) (k:ℕ) (hk:k≤familyN r) :
    desc (familyRot r R) 1 (k*familyL R)=Rz ((k:ℝ)*(familyA r/2)) := by
  induction k with
  | zero => simp [desc]
  | succ k ih =>
    have hblock:=family_block_rot r R hR ⟨k,by omega⟩
    rw [Nat.succ_mul,desc_add,show 1+k*familyL R=k*familyL R+1 by omega,hblock,ih (by omega),Rz_add]
    congr 1
    push_cast
    ring

theorem family_saturation (r R:ℕ) (hR:0<R) :
    response (familyM r R) theta0 (fun j=>familyCoeff r R j/2)=1 := by
  have hpre:=family_prefix_rot r R hR (familyN r) le_rfl
  let B:=familyN r*familyL R
  have hB:familyM r R=B+4:=rfl
  have hgap : desc (familyRot r R) (B+1) 3=1 := by
    rw [desc_congr (g:=fun _=>(1:M2)) ?_,desc_const_one]
    intro j jlo jhi
    unfold familyRot
    rw [familyCoeff_gap r R (by change B<j;omega) (by rw [hB];omega),zero_div,axisRot_zero]
  have htop:familyRot r R (B+4)=Rz (familyA r/2) := by
    rw [←hB]
    simp [familyRot,familyCoeff_sentinel,axisRot,familyM_mod4]
  have hlast : desc (familyRot r R) (B+1) 4=Rz (familyA r/2) := by
    rw [show 4=3+1 by norm_num,desc,show B+1+3=B+4 by omega,htop,hgap,mul_one]
  have hrot : desc (familyRot r R) 1 (familyM r R)=Rz (Real.pi/4) := by
    rw [hB,desc_add,show 1+B=B+1 by omega,hlast]
    change Rz (familyA r/2)*desc (familyRot r R) 1 (familyN r*familyL R)=_
    rw [hpre,Rz_add]
    congr 1
    unfold familyA
    have hn:0<(familyN r:ℝ):=by exact_mod_cast familyN_pos r
    field_simp
    ring
  apply pulse_saturation
  · rw [familyCoeff_zero,zero_div]
  · exact hrot

def familyVector (r R:ℕ) : Phase (familyM r R) :=
  fun j=>familyCoeff r R j.val

theorem familyVector_top (r R:ℕ) :
    familyVector r R (Fin.last (familyM r R))≠0 := by
  simp only [familyVector,Fin.val_last,familyCoeff_sentinel]
  exact ne_of_gt (familyA_pos r)

theorem extend_half_family (r R:ℕ) :
    extend ((1/2:ℝ) • familyVector r R)=fun j=>familyCoeff r R j/2 := by
  funext j
  by_cases hj:j<familyM r R+1
  · simp [extend,hj,familyVector,Pi.smul_apply,smul_eq_mul]
    ring
  · simp [extend,hj,familyCoeff_above r R (by omega : familyM r R<j)]

theorem family_first_saturates (r R:ℕ) (hR:0<R) :
    response (familyM r R) theta0 (extend ((1/2:ℝ) • familyVector r R))=1 := by
  rw [extend_half_family]
  exact family_saturation r R hR

theorem familyVector_bound (r R:ℕ) (hR:0<R) (θ:ℝ) :
    |synth (familyM r R) (familyVector r R) θ|≤familyBound r R := by
  unfold synth familyVector
  rw [Fin.sum_univ_eq_sum_range (fun j=>familyCoeff r R j*Real.cos (2*(j:ℝ)*θ))]
  have h:=familyCoeff_sup r R hR (2*θ)
  convert h using 2
  apply Finset.sum_congr rfl
  intro j _
  congr 2
  ring

#print axioms family_first_saturates
#print axioms familyVector_bound
end
end A38
