module
public import A38Proof.PulseCore
public import A38Proof.SmallTrig

@[expose] public section
open scoped BigOperators
namespace A38
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
noncomputable section

/-- A carrier plus two sine-generated cosine sidebands, with local center C. -/
def blockPulse (R C:ℕ) (a s:ℝ) (j:ℕ) : ℝ :=
  if j=C then s*a else if s=(-1:ℝ) then
    -(Real.pi/(R:ℝ))*sideWeight R (j-C+(C-j))*
      Real.sin (((j-C+(C-j):ℕ):ℝ)*Real.pi/2)
  else 0

def sideAngle (R l:ℕ) : ℝ :=
  (Real.pi/(2*(R:ℝ)))*sideWeight R l

theorem sin_quarter_one (l:ℕ) (hl:l%4=1) :
    Real.sin ((l:ℝ)*Real.pi/2)=1 := by
  have h : l=l%4+4*(l/4) := by omega
  have hn : (l:ℝ)=1+4*((l/4:ℕ):ℝ) := by exact_mod_cast (by omega : l=1+4*(l/4))
  rw [show (l:ℝ)*Real.pi/2=Real.pi/2+(↑(l/4):ℝ)*(2*Real.pi) by rw [hn];ring,
    Real.sin_add_nat_mul_two_pi,Real.sin_pi_div_two]

theorem sin_quarter_three (l:ℕ) (hl:l%4=3) :
    Real.sin ((l:ℝ)*Real.pi/2)=(-1:ℝ) := by
  have hn : (l:ℝ)=3+4*((l/4:ℕ):ℝ) := by exact_mod_cast (by omega : l=3+4*(l/4))
  rw [show (l:ℝ)*Real.pi/2=(Real.pi/2+Real.pi)+(↑(l/4):ℝ)*(2*Real.pi) by rw [hn];ring,
    Real.sin_add_nat_mul_two_pi,Real.sin_add_pi,Real.sin_pi_div_two]

theorem upper_factor (R C:ℕ) (a:ℝ) (hC:C%4=0) (j:ℕ) (hj:C<j) :
    axisRot j (blockPulse R C a (-1) j/2)=Ry (sideAngle R (j-C)) := by
  have hd : j-C+(C-j)=j-C:=by omega
  unfold blockPulse
  simp only [ite_eq_right (by omega : j≠C),ite_eq_left (rfl : (-1:ℝ)=(-1:ℝ)),hd]
  by_cases hz:sideWeight R (j-C)=0
  · simp [hz,sideAngle]
  have hodd: (j-C)%2=1 := (sideWeight_support hz).2.2
  have hmod : j%4=(j-C)%4 := by omega
  have hh : (j-C)%4=1∨(j-C)%4=3:=by omega
  rcases hh with h|h
  · rw [axisRot,hmod,h,sin_quarter_one _ h]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    congr 1
    unfold sideAngle
    ring
  · rw [axisRot,hmod,h,sin_quarter_three _ h]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    congr 1
    unfold sideAngle
    ring

theorem lower_factor (R C:ℕ) (a:ℝ) (hC:C%4=0) (j:ℕ) (hj:j<C) :
    axisRot j (blockPulse R C a (-1) j/2)=Ry (-sideAngle R (C-j)) := by
  have hd : j-C+(C-j)=C-j:=by omega
  unfold blockPulse
  simp only [ite_eq_right (by omega : j≠C),ite_eq_left (rfl : (-1:ℝ)=(-1:ℝ)),hd]
  by_cases hz:sideWeight R (C-j)=0
  · simp [hz,sideAngle]
  have hodd: (C-j)%2=1 := (sideWeight_support hz).2.2
  have hh : (C-j)%4=1∨(C-j)%4=3:=by omega
  rcases hh with h|h
  · have hm:j%4=3:=by omega
    rw [axisRot,hm,sin_quarter_one _ h]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    congr 1
    unfold sideAngle
    ring
  · have hm:j%4=1:=by omega
    rw [axisRot,hm,sin_quarter_three _ h]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    congr 1
    unfold sideAngle
    ring

theorem weight_sum_to (R n:ℕ) (hn:sideLimit R≤n) :
    (∑ l ∈ Finset.range n,sideWeight R l)=(R:ℝ) := by
  rw [←sideWeight_sum R]
  symm
  apply Finset.sum_subset (Finset.range_mono hn)
  intro l _ hl
  by_contra hz
  exact hl (Finset.mem_range.mpr (sideWeight_support hz).2.1)

theorem sum_shift_zero (f:ℕ→ℝ) (h:f 0=0) (n:ℕ) :
    (∑ i ∈ Finset.range n,f (i+1))=∑ i ∈ Finset.range (n+1),f i := by
  induction n with
  | zero => simp [h]
  | succ n ih =>
    calc
      _ = (∑ i ∈ Finset.range n,f (i+1))+f (n+1) := Finset.sum_range_succ _ _
      _ = (∑ i ∈ Finset.range (n+1),f i)+f (n+1) := by rw [ih]
      _ = _ := (Finset.sum_range_succ _ _).symm

theorem upper_weight_sum (R C:ℕ) (hc:sideLimit R≤C) :
    (∑ i ∈ Finset.range C,sideWeight R ((C+1+i)-C))=(R:ℝ) := by
  calc
    _ = ∑ i ∈ Finset.range C,sideWeight R (i+1) := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      omega
    _ = ∑ i ∈ Finset.range (C+1),sideWeight R i :=
      sum_shift_zero _ (sideWeight_zero_of_even (R:=R) (l:=0) (by decide)) _
    _ = _ := weight_sum_to R (C+1) (by omega)

theorem lower_weight_sum (R C:ℕ) (hc:sideLimit R≤C) (hp:0<C) :
    (∑ i ∈ Finset.range (C-1),sideWeight R (C-(1+i)))=(R:ℝ) := by
  calc
    _ = ∑ i ∈ Finset.range (C-1),sideWeight R (i+1) := by
      rw [←Finset.sum_range_reflect (fun i=>sideWeight R (i+1)) (C-1)]
      apply Finset.sum_congr rfl
      intro i hi
      have hil:=Finset.mem_range.mp hi
      congr 1
      omega
    _ = ∑ i ∈ Finset.range ((C-1)+1),sideWeight R i :=
      sum_shift_zero _ (sideWeight_zero_of_even (R:=R) (l:=0) (by decide)) _
    _ = _ := weight_sum_to R ((C-1)+1) (by omega)

theorem desc_const_one (s n:ℕ) : desc (fun _=> (1:M2)) s n=1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [desc,ih]

theorem desc_center_split (f:ℕ→M2) (C:ℕ) (hp:0<C) :
    desc f 1 (2*C)=desc f (C+1) C * f C * desc f 1 (C-1) := by
  have hlow:desc f 1 C=f C*desc f 1 (C-1) := by
    have he:C=C-1+1:=by omega
    conv_lhs => rw [he,desc]
    rw [show 1+(C-1)=C by omega]
  calc
    desc f 1 (2*C) = desc f (1+C) C*desc f 1 C := by
      have he:2*C=C+C:=by omega
      rw [he,desc_add]
    _ = _ := by rw [show 1+C=C+1 by omega,hlow,mul_assoc]

theorem block_pulse_plus (R C:ℕ) (a:ℝ) (hc:C%4=0) (hp:0<C) :
    desc (fun j=>axisRot j (blockPulse R C a 1 j/2)) 1 (2*C)=Rz (a/2) := by
  let f:ℕ→M2:=fun j=>axisRot j (blockPulse R C a 1 j/2)
  have hf : ∀j, j≠C→f j=1 := by
    intro j hj
    simp [f,blockPulse,hj,show (1:ℝ)≠-1 by norm_num]
  have hU:desc f (C+1) C=1 := by
    rw [desc_congr (g:=fun _=> (1:M2)) (fun j hj _=>hf j (by omega)),desc_const_one]
  have hL:desc f 1 (C-1)=1 := by
    rw [desc_congr (g:=fun _=> (1:M2)) (fun j _ hj=>hf j (by omega)),desc_const_one]
  change desc f 1 (2*C)=_
  rw [desc_center_split f C hp,hU,hL]
  simp [f,blockPulse,axisRot,hc]

theorem block_pulse_minus (R C:ℕ) (a:ℝ) (hr:0<R)
    (hc:C%4=0) (hp:0<C) (hlim:sideLimit R≤C) :
    desc (fun j=>axisRot j (blockPulse R C a (-1) j/2)) 1 (2*C)=Rz (a/2) := by
  let f:ℕ→M2:=fun j=>axisRot j (blockPulse R C a (-1) j/2)
  have hr' : (R:ℝ)≠0:=by positivity
  have hu:desc f (C+1) C=Ry (Real.pi/2) := by
    rw [desc_congr (g:=fun j=>Ry (sideAngle R (j-C))) (fun j hj _=>upper_factor R C a hc j (by omega)),
      desc_Ry]
    congr 1
    unfold sideAngle
    rw [←Finset.mul_sum,upper_weight_sum R C hlim]
    field_simp
  have hl:desc f 1 (C-1)=Ry (-Real.pi/2) := by
    rw [desc_congr (g:=fun j=>Ry (-sideAngle R (C-j))) (fun j _ hj=>lower_factor R C a hc j (by omega)),
      desc_Ry]
    congr 1
    unfold sideAngle
    rw [Finset.sum_neg_distrib,←Finset.mul_sum,lower_weight_sum R C hlim hp]
    field_simp
  change desc f 1 (2*C)=_
  rw [desc_center_split f C hp,hu,hl]
  have hf:f C=Rz (-(a/2)) := by
    simp [f,blockPulse,axisRot,hc,neg_div]
  rw [hf,ry_flip]
  simp

theorem block_pulse_eval (R C:ℕ) (a s:ℝ) (hr:0<R) (hs:s=1∨s=(-1:ℝ))
    (hc:C%4=0) (hp:0<C) (hlim:sideLimit R≤C) :
    desc (fun j=>axisRot j (blockPulse R C a s j/2)) 1 (2*C)=Rz (a/2) := by
  rcases hs with rfl|rfl
  · exact block_pulse_plus R C a hc hp
  · exact block_pulse_minus R C a hr hc hp hlim

#print axioms block_pulse_eval
end
end A38
