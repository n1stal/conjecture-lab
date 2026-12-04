module
public import A38Proof.Physical
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.NormNum

@[expose] public section
open scoped Matrix BigOperators
open Matrix
namespace A38
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section

def theta0 : ℝ := Real.pi/4

def axisRot (j:ℕ) (a:ℝ) : M2 :=
  if j%4=0 then Rz a else if j%4=1 then Ry (-a)
  else if j%4=2 then Rz (-a) else Ry a

@[simp] theorem axisRot_zero (j:ℕ) : axisRot j 0=1 := by
  simp [axisRot]

theorem axisRot_period (L j:ℕ) (hL:L%4=0) (a:ℝ) :
    axisRot (L+j) a=axisRot j a := by
  simp [axisRot,Nat.add_mod,hL]

private theorem rz_w_ry (a:ℝ) : Rz a*W theta0=W theta0*Ry (-a) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Rz,Ry,W,theta0,Matrix.mul_apply,Fin.sum_univ_two,Real.sin_neg,Real.cos_neg,
      Real.cos_pi_div_four,Real.sin_pi_div_four,-Complex.ofReal_cos,-Complex.ofReal_sin] <;>
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

private theorem ry_w_rz (a:ℝ) : Ry a*W theta0=W theta0*Rz a := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Rz,Ry,W,theta0,Matrix.mul_apply,Fin.sum_univ_two,
      Real.cos_pi_div_four,Real.sin_pi_div_four,-Complex.ofReal_cos,-Complex.ofReal_sin] <;>
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

theorem axis_step (j:ℕ) (a:ℝ) :
    axisRot j a*W theta0=W theta0*axisRot (j+1) a := by
  have h : j%4=0∨j%4=1∨j%4=2∨j%4=3:=by omega
  rcases h with h|h|h|h
  · simp [axisRot,h,show (j+1)%4=1 by omega,rz_w_ry]
  · simp [axisRot,h,show (j+1)%4=2 by omega,ry_w_rz]
  · simp [axisRot,h,show (j+1)%4=3 by omega,rz_w_ry]
  · simp [axisRot,h,show (j+1)%4=0 by omega,ry_w_rz]

theorem axis_pull (j:ℕ) (a:ℝ) :
    Rz a*W ((j:ℝ)*theta0)=W ((j:ℝ)*theta0)*axisRot j a := by
  induction j with
  | zero => simp [axisRot]
  | succ j ih =>
    have hangle : ((j+1:ℕ):ℝ)*theta0=(j:ℝ)*theta0+theta0:=by push_cast; ring
    rw [hangle,←W_add,←mul_assoc,ih,mul_assoc,axis_step,←mul_assoc]

/-- Descending matrix product of the interval s,s+1,...,s+n−1. -/
def desc (f:ℕ→M2) (s:ℕ) : ℕ→M2
  | 0 => 1
  | n+1 => f (s+n)*desc f s n

theorem desc_congr {f g:ℕ→M2} {s n:ℕ}
    (h:∀ j, s≤j → j<s+n → f j=g j) : desc f s n=desc g s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [desc,desc,h _ (by omega) (by omega),ih]
    intro j hj hlt
    exact h j hj (by omega)

theorem desc_add (f:ℕ→M2) (s a b:ℕ) :
    desc f s (a+b)=desc f (s+a) b*desc f s a := by
  induction b with
  | zero => simp [desc]
  | succ b ih =>
    rw [show a+(b+1)=a+b+1 by omega,desc,desc,ih]
    rw [show s+(a+b)=s+a+b by omega,mul_assoc]

theorem desc_shift (f:ℕ→M2) (s n L:ℕ) :
    desc f (L+s) n=desc (fun j=>f (L+j)) s n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [desc,desc,ih]; congr 2; omega

theorem desc_Ry (f:ℕ→ℝ) (s n:ℕ) :
    desc (fun j=>Ry (f j)) s n=Ry (∑ j ∈ Finset.range n, f (s+j)) := by
  induction n with
  | zero => simp [desc]
  | succ n ih =>
    rw [desc,ih,Ry_add,Finset.sum_range_succ]
    congr 1
    ring

theorem desc_Rz (f:ℕ→ℝ) (s n:ℕ) :
    desc (fun j=>Rz (f j)) s n=Rz (∑ j ∈ Finset.range n, f (s+j)) := by
  induction n with
  | zero => simp [desc]
  | succ n ih =>
    rw [desc,ih,Rz_add,Finset.sum_range_succ]
    congr 1
    ring

theorem half_pull (m:ℕ) (φ:ℕ→ℝ) :
    half m theta0 φ=W ((m:ℝ)*theta0)*desc (fun j=>axisRot j (φ j)) 1 m := by
  induction m with
  | zero => simp [half,desc]
  | succ m ih =>
    rw [half,ih,desc]
    have hangle : ((m+1:ℕ):ℝ)*theta0=theta0+(m:ℝ)*theta0:=by push_cast; ring
    rw [mul_assoc (Rz _) (W _),←mul_assoc (W _),W_add,←mul_assoc,
      ←hangle,axis_pull]
    simp only [mul_assoc,Nat.add_comm 1 m]

theorem ry_flip (a:ℝ) : Ry (Real.pi/2)*Rz a*Ry (-Real.pi/2)=Rz (-a) := by
  rw [show -Real.pi/2=-(Real.pi/2) by ring]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Ry,Rz,Matrix.mul_apply,Fin.sum_univ_two,Real.sin_neg,Real.cos_neg,
      Real.sin_pi_div_two,Real.cos_pi_div_two,-Complex.ofReal_cos,-Complex.ofReal_sin] <;> ring

theorem pulse_saturation (m:ℕ) (φ:ℕ→ℝ) (h0:φ 0=0)
    (hrot:desc (fun j=>axisRot j (φ j)) 1 m=Rz (Real.pi/4)) :
    response m theta0 φ=1 := by
  have hz : Rz (Real.pi/2)=coordMat ⟨0,1,0⟩ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Rz,coordMat,Real.sin_pi_div_two,Real.cos_pi_div_two]
  have hW : W ((m:ℝ)*theta0)*Rz (Real.pi/2)*W ((m:ℝ)*theta0)=Rz (Real.pi/2) := by
    rw [hz,mat_pushW]
    simp [pushW]
  simp only [response,qsp,half_pull,hrot,h0,mul_zero,Rz_zero,mul_one,
    Matrix.transpose_mul,Rz_transpose,W_transpose]
  rw [mul_assoc (W _),←mul_assoc (Rz _),Rz_add]
  rw [show Real.pi/4+Real.pi/4=Real.pi/2 by ring,←mul_assoc,hW]
  simp [Rz]

#print axioms axis_pull
#print axioms pulse_saturation
end
end A38
