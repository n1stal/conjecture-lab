module

public import A38Proof.SmallTrig
public import A38Proof.RudinShapiro
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section
noncomputable section
namespace A38
open scoped BigOperators
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false

def familyN (r:ℕ):ℕ := 2^r
def familyL (R:ℕ):ℕ := 4*sideLimit R
def familyC (R:ℕ):ℕ := familyL R/2
def familyA (r:ℕ):ℝ := Real.pi/(2*(familyN r:ℝ)+2)
def familyM (r R:ℕ):ℕ := familyN r*familyL R+4

lemma familyN_pos (r:ℕ):0<familyN r := by unfold familyN;positivity
lemma sideLimit_pos (R:ℕ):0<sideLimit R := by unfold sideLimit;positivity
lemma familyL_pos (R:ℕ):0<familyL R := by
  unfold familyL
  exact Nat.mul_pos (by decide) (sideLimit_pos R)
lemma familyC_eq (R:ℕ):familyC R=2*sideLimit R := by
  unfold familyC familyL
  omega
lemma familyC_pos (R:ℕ):0<familyC R := by
  rw [familyC_eq];have := sideLimit_pos R;omega
lemma sideLimit_le_C (R:ℕ):sideLimit R≤familyC R := by rw [familyC_eq];omega
lemma familyC_le_L (R:ℕ):familyC R≤familyL R := by
  rw [familyC_eq];unfold familyL;omega
lemma familyL_mod4 (R:ℕ):familyL R%4=0 := by unfold familyL;omega
lemma familyC_mod4 (R:ℕ):familyC R%4=0 := by
  rw [familyC_eq];unfold sideLimit;rw [pow_succ];omega
lemma familyM_mod4 (r R:ℕ):familyM r R%4=0 := by
  unfold familyM familyL
  rw [show familyN r*(4*sideLimit R)+4=4*(familyN r*sideLimit R+1) by ring]
  omega
lemma familyA_pos (r:ℕ):0<familyA r := by unfold familyA;positivity

def sideCoeff (R l:ℕ):ℝ :=
  -(Real.pi/(R:ℝ))*sideWeight R l*Real.sin ((l:ℝ)*Real.pi/2)

/-- One carrier pulse block. The two side coefficients at equal odd
distance are identical; their axes are opposite after removal of W. -/
def blockCoeff (R:ℕ)(a s:ℝ)(j:ℕ):ℝ :=
  if j=familyC R then s*a else
  if s= -1 then -(Real.pi/(R:ℝ))*sideWeight R (j-familyC R+(familyC R-j))*
    Real.sin (((j-familyC R+(familyC R-j):ℕ):ℝ)*Real.pi/2) else 0

lemma blockCoeff_center (R:ℕ)(a s:ℝ):
    blockCoeff R a s (familyC R)=s*a := by simp [blockCoeff]

lemma blockCoeff_off (R:ℕ)(a s:ℝ){j:ℕ}(hj:j≠familyC R):
    blockCoeff R a s j=
      if s= -1 then -(Real.pi/(R:ℝ))*sideWeight R (j-familyC R+(familyC R-j))*
        Real.sin (((j-familyC R+(familyC R-j):ℕ):ℝ)*Real.pi/2) else 0 := by
  unfold blockCoeff
  rw [ite_eq_right hj]

lemma sideCoeff_zero_of_weight {R l:ℕ}(h:sideWeight R l=0):sideCoeff R l=0 := by
  simp [sideCoeff,h]
lemma sideCoeff_zero_outside {R l:ℕ}(h:¬l<sideLimit R):sideCoeff R l=0 := by
  apply sideCoeff_zero_of_weight
  by_contra hw
  exact h (sideWeight_support hw).2.1
lemma sideCoeff_zero (R:ℕ):sideCoeff R 0=0 := by
  exact sideCoeff_zero_of_weight (sideWeight_zero_of_even (by decide))

def rsNat (r k:ℕ):ℝ := rsScale r*(rsPair r).1 k
lemma rsNat_fin (r:ℕ)(k:Fin (familyN r)):rsNat r k.val=rs r k := rfl

/-- Actual global coefficients, with disjoint complete carrier blocks
and one positive sentinel. The finite sum is a disjoint injection, not
a numerical approximation; exactly one block can contribute at each j. -/
def familyCoeff (r R j:ℕ):ℝ :=
  if j=familyM r R then familyA r else
    ∑ k ∈ Finset.range (familyN r),
      if k*familyL R<j ∧ j≤(k+1)*familyL R then
        blockCoeff R (familyA r) (rsNat r k) (j-k*familyL R) else 0

lemma familyCoeff_block_nat (r R:ℕ){k j:ℕ}(hk:k<familyN r)
    (hj:0<j)(hjL:j≤familyL R):
    familyCoeff r R (k*familyL R+j)=
      blockCoeff R (familyA r) (rsNat r k) j := by
  have hbound : k*familyL R+j≤(k+1)*familyL R := by rw [Nat.add_mul,Nat.one_mul];omega
  have htop : (k+1)*familyL R≤familyN r*familyL R := Nat.mul_le_mul_right _ (by omega)
  have hsent : k*familyL R+j≠familyM r R := by unfold familyM;omega
  unfold familyCoeff
  rw [ite_eq_right hsent,Finset.sum_eq_single k]
  · rw [ite_eq_left ⟨by omega,hbound⟩,Nat.add_sub_cancel_left]
  · intro i hi hine
    apply ite_eq_right
    rintro ⟨hi1,hi2⟩
    rcases lt_or_gt_of_ne hine with hib|hia
    · have h := Nat.mul_le_mul_right (familyL R) (Nat.succ_le_of_lt hib)
      change (i + 1) * familyL R ≤ k * familyL R at h
      omega
    · have h := Nat.mul_le_mul_right (familyL R) (Nat.succ_le_of_lt hia)
      change (k + 1) * familyL R ≤ i * familyL R at h
      omega
  · intro h
    exact (h (Finset.mem_range.mpr hk)).elim

lemma familyCoeff_block (r R:ℕ)(k:Fin (familyN r)){j:ℕ}
    (hj:0<j)(hjL:j≤familyL R):
    familyCoeff r R (k.val*familyL R+j)=
      blockCoeff R (familyA r) (rs r k) j := by
  rw [familyCoeff_block_nat r R k.isLt hj hjL,rsNat_fin]

lemma familyCoeff_zero (r R:ℕ):familyCoeff r R 0=0 := by
  have h : (0:ℕ)≠familyM r R := by unfold familyM;omega
  unfold familyCoeff
  rw [ite_eq_right h]
  apply Finset.sum_eq_zero
  intro k hk
  exact ite_eq_right (by omega)

lemma familyCoeff_sentinel (r R:ℕ):familyCoeff r R (familyM r R)=familyA r := by
  simp [familyCoeff]

lemma familyCoeff_after (r R:ℕ){j:ℕ}(hj:familyN r*familyL R<j):
    familyCoeff r R j=if j=familyM r R then familyA r else 0 := by
  unfold familyCoeff
  split_ifs with h
  · rfl
  · apply Finset.sum_eq_zero
    intro k hk
    have htop := Nat.mul_le_mul_right (familyL R) (show k+1≤familyN r by
      have := Finset.mem_range.mp hk;omega)
    exact ite_eq_right (by omega)

lemma familyCoeff_gap (r R:ℕ){j:ℕ}(h1:familyN r*familyL R<j)
    (h2:j<familyM r R):familyCoeff r R j=0 := by
  rw [familyCoeff_after r R h1,ite_eq_right (by omega)]

lemma familyCoeff_above (r R:ℕ){j:ℕ}(hj:familyM r R<j):familyCoeff r R j=0 := by
  have h : familyN r*familyL R<j := by unfold familyM at hj;omega
  rw [familyCoeff_after r R h,ite_eq_right (by omega)]

/-- Regroup the two sidebands as literal delta coefficients. -/
lemma side_upper_sum (R j:ℕ):
    (∑ l ∈ Finset.range (sideLimit R),if j=familyC R+l then sideCoeff R l else 0)=
      if familyC R≤j then sideCoeff R (j-familyC R) else 0 := by
  by_cases h:familyC R≤j
  · rw [ite_eq_left h,Finset.sum_eq_single (j-familyC R)]
    · rw [ite_eq_left (by omega : j=familyC R+(j-familyC R))]
    · intro l hl hl'
      exact ite_eq_right (by omega)
    · intro hmem
      rw [ite_eq_left (by omega : j=familyC R+(j-familyC R))]
      exact sideCoeff_zero_outside (fun hh=>hmem (Finset.mem_range.mpr hh))
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro l hl
    exact ite_eq_right (by omega)

lemma side_lower_sum (R j:ℕ):
    (∑ l ∈ Finset.range (sideLimit R),if j=familyC R-l then sideCoeff R l else 0)=
      if j≤familyC R then sideCoeff R (familyC R-j) else 0 := by
  by_cases h:j≤familyC R
  · rw [ite_eq_left h,Finset.sum_eq_single (familyC R-j)]
    · rw [ite_eq_left (by omega : j=familyC R-(familyC R-j))]
    · intro l hl hl'
      have hlC : l≤familyC R := (Finset.mem_range.mp hl).le.trans (sideLimit_le_C R)
      exact ite_eq_right (by omega)
    · intro hmem
      rw [ite_eq_left (by omega : j=familyC R-(familyC R-j))]
      exact sideCoeff_zero_outside (fun hh=>hmem (Finset.mem_range.mpr hh))
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro l hl
    exact ite_eq_right (by omega)

lemma blockCoeff_delta (R:ℕ)(a s:ℝ)(j:ℕ):
    blockCoeff R a s j=(if j=familyC R then s*a else 0)+
      if s= -1 then
        (∑ l ∈ Finset.range (sideLimit R),if j=familyC R+l then sideCoeff R l else 0)+
        (∑ l ∈ Finset.range (sideLimit R),if j=familyC R-l then sideCoeff R l else 0)
      else 0 := by
  rw [side_upper_sum,side_lower_sum]
  by_cases hj:j=familyC R
  · subst j
    simp [blockCoeff,sideCoeff_zero]
  · rw [blockCoeff_off R a s hj,ite_eq_right hj,zero_add]
    by_cases hs:s= -1
    · rw [ite_eq_left hs,ite_eq_left hs]
      rcases lt_or_gt_of_ne hj with h|h
      · rw [ite_eq_right (by omega : ¬familyC R≤j),ite_eq_left h.le,zero_add]
        simp [sideCoeff,show j-familyC R=0 by omega]
      · rw [ite_eq_left h.le,ite_eq_right (by omega : ¬j≤familyC R),add_zero]
        simp [sideCoeff,show familyC R-j=0 by omega]
    · rw [ite_eq_right hs,ite_eq_right hs]

lemma delta_cos_sum (L c shift:ℕ)(hc:0<c)(hcl:c≤L)(a t:ℝ):
    (∑ j ∈ Finset.range L,(if j+1=c then a else 0)*
      Real.cos (((shift+(j+1):ℕ):ℝ)*t))=
      a*Real.cos (((shift+c:ℕ):ℝ)*t) := by
  rw [Finset.sum_eq_single (c-1)]
  · rw [show c-1+1=c by omega,ite_eq_left rfl]
  · intro b hb hbc
    rw [ite_eq_right (by omega : b+1≠c),zero_mul]
  · intro hn
    exact (hn (Finset.mem_range.mpr (by omega))).elim

lemma cos_odd_half_pi {l:ℕ}(hl:l%2=1):Real.cos ((l:ℝ)*Real.pi/2)=0 := by
  let k:=l/2
  have he:l=2*k+1 := by dsimp [k];omega
  rw [he,show ((2*k+1:ℕ):ℝ)*Real.pi/2=(k:ℝ)*Real.pi+Real.pi/2 by push_cast;ring,
    Real.cos_add_pi_div_two,Real.sin_nat_mul_pi,neg_zero]

lemma side_cos_pair (R shift l:ℕ)(hl:l<sideLimit R)(t:ℝ):
    sideCoeff R l*Real.cos (((shift+(familyC R+l):ℕ):ℝ)*t)+
      sideCoeff R l*Real.cos (((shift+(familyC R-l):ℕ):ℝ)*t)=
      (2*Real.pi/(R:ℝ))*Real.cos (((shift+familyC R:ℕ):ℝ)*t)*
        (sideWeight R l*Real.sin ((l:ℝ)*(t-Real.pi/2))) := by
  by_cases hw:sideWeight R l=0
  · simp [sideCoeff,hw]
  · have hodd := (sideWeight_support hw).2.2
    have hc := cos_odd_half_pi hodd
    have hle:l≤familyC R := hl.le.trans (sideLimit_le_C R)
    have hsin:Real.sin ((l:ℝ)*(t-Real.pi/2))=
        -Real.cos ((l:ℝ)*t)*Real.sin ((l:ℝ)*Real.pi/2) := by
      rw [show (l:ℝ)*(t-Real.pi/2)=(l:ℝ)*t-(l:ℝ)*Real.pi/2 by ring,Real.sin_sub,hc]
      ring
    rw [show ((shift+(familyC R+l):ℕ):ℝ)*t=((shift+familyC R:ℕ):ℝ)*t+(l:ℝ)*t by push_cast;ring,
      show ((shift+(familyC R-l):ℕ):ℝ)*t=((shift+familyC R:ℕ):ℝ)*t-(l:ℝ)*t by push_cast [Nat.cast_sub hle];ring,
      Real.cos_add,Real.cos_sub,hsin]
    unfold sideCoeff
    ring

/-- Exact carrier/sideband identity, with no high-frequency approximation. -/
lemma block_cos_formula (R:ℕ)(a s:ℝ)(shift:ℕ)(t:ℝ):
    (∑ j ∈ Finset.range (familyL R),blockCoeff R a s (j+1)*
      Real.cos (((shift+(j+1):ℕ):ℝ)*t))=
      s*a*Real.cos (((shift+familyC R:ℕ):ℝ)*t)+
      if s= -1 then
        (2*Real.pi/(R:ℝ))*Real.cos (((shift+familyC R:ℕ):ℝ)*t)*oddS R (t-Real.pi/2)
      else 0 := by
  let C:=familyC R
  let M:=sideLimit R
  let L:=familyL R
  have hC:0<C:=familyC_pos R
  have hCL:C≤L:=familyC_le_L R
  have hM:0<M:=sideLimit_pos R
  have hCE:C=2*M:=familyC_eq R
  have hLE:L=4*M:=rfl
  have hU:
      (∑ j ∈ Finset.range L,
        (∑ l ∈ Finset.range M,if j+1=C+l then sideCoeff R l else 0)*
          Real.cos (((shift+(j+1):ℕ):ℝ)*t))=
        ∑ l ∈ Finset.range M,sideCoeff R l*Real.cos (((shift+(C+l):ℕ):ℝ)*t) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l hl
    exact delta_cos_sum L (C+l) shift (by omega) (by have := Finset.mem_range.mp hl;omega) _ _
  have hD:
      (∑ j ∈ Finset.range L,
        (∑ l ∈ Finset.range M,if j+1=C-l then sideCoeff R l else 0)*
          Real.cos (((shift+(j+1):ℕ):ℝ)*t))=
        ∑ l ∈ Finset.range M,sideCoeff R l*Real.cos (((shift+(C-l):ℕ):ℝ)*t) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l hl
    exact delta_cos_sum L (C-l) shift (by have := Finset.mem_range.mp hl;omega) (by omega) _ _
  by_cases hs:s= -1
  · simp_rw [blockCoeff_delta,ite_eq_left hs,add_mul]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
    change (∑ j ∈ Finset.range L,(if j+1=C then s*a else 0)*Real.cos (((shift+(j+1):ℕ):ℝ)*t))+
      ((∑ j ∈ Finset.range L,(∑ l ∈ Finset.range M,if j+1=C+l then sideCoeff R l else 0)*Real.cos (((shift+(j+1):ℕ):ℝ)*t))+
      (∑ j ∈ Finset.range L,(∑ l ∈ Finset.range M,if j+1=C-l then sideCoeff R l else 0)*Real.cos (((shift+(j+1):ℕ):ℝ)*t)))=_
    rw [delta_cos_sum L C shift hC hCL,hU,hD,←Finset.sum_add_distrib]
    congr 1
    unfold oddS
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    exact side_cos_pair R shift l (Finset.mem_range.mp hl) t
  · simp_rw [blockCoeff_delta,ite_eq_right hs,add_zero]
    exact delta_cos_sum L C shift hC hCL (s*a) t

lemma sum_shift_blocks (L n:ℕ)(f:ℕ→ℝ):
    (∑ j ∈ Finset.range (n*L),f (j+1))=
      ∑ k ∈ Finset.range n,∑ j ∈ Finset.range L,f (k*L+(j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,Finset.sum_range_succ,ih]
    congr 1

lemma family_cos_blocks (r R:ℕ)(t:ℝ):
    (∑ j ∈ Finset.range (familyM r R+1),familyCoeff r R j*Real.cos ((j:ℝ)*t))=
      (∑ k ∈ Finset.range (familyN r),∑ j ∈ Finset.range (familyL R),
        blockCoeff R (familyA r) (rsNat r k) (j+1)*
          Real.cos (((k*familyL R+(j+1):ℕ):ℝ)*t))+
        familyA r*Real.cos ((familyM r R:ℝ)*t) := by
  let n:=familyN r
  let L:=familyL R
  let f:ℕ→ℝ:=fun j=>familyCoeff r R j*Real.cos ((j:ℝ)*t)
  change (∑ j ∈ Finset.range (familyM r R+1),f j)=_
  rw [show familyM r R+1=1+(n*L+4) by unfold familyM;dsimp [n,L];omega,
    Finset.sum_range_add]
  have h0 : f 0=0 := by simp [f,familyCoeff_zero]
  rw [Finset.sum_range_one,h0,zero_add]
  have hcomm : (∑ j ∈ Finset.range (n*L+4),f (1+j))=
      ∑ j ∈ Finset.range (n*L+4),f (j+1) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Nat.add_comm 1 j]
  rw [hcomm,Finset.sum_range_add,sum_shift_blocks]
  have hcore:
      (∑ k ∈ Finset.range n,∑ j ∈ Finset.range L,f (k*L+(j+1)))=
      ∑ k ∈ Finset.range n,∑ j ∈ Finset.range L,
        blockCoeff R (familyA r) (rsNat r k) (j+1)*
          Real.cos (((k*L+(j+1):ℕ):ℝ)*t) := by
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [f,n,L] at *
    rw [familyCoeff_block_nat r R (Finset.mem_range.mp hk) (by omega) (by have := Finset.mem_range.mp hj;omega)]
  have hlast : (∑ j ∈ Finset.range 4,f (n*L+j+1))=
      familyA r*Real.cos ((familyM r R:ℝ)*t) := by
    rw [Finset.sum_eq_single 3]
    · rw [show n*L+3+1=familyM r R by rfl]
      simp [f,familyCoeff_sentinel]
    · intro j hj hne
      have hj' := Finset.mem_range.mp hj
      have h1:familyN r*familyL R<n*L+j+1 := by dsimp [n,L];omega
      have h2:n*L+j+1<familyM r R := by unfold familyM;dsimp [n,L];omega
      simp [f,familyCoeff_gap r R h1 h2]
    · intro h;exact (h (by decide)).elim
  rw [hcore,hlast]

def carrier (R k:ℕ):ℕ := k*familyL R+familyC R

/-- Exact expansion into the bounded Rudin--Shapiro carrier polynomial,
negative-carrier sidebands, and the one positive sentinel. -/
theorem family_cos_formula (r R:ℕ)(t:ℝ):
    (∑ j ∈ Finset.range (familyM r R+1),familyCoeff r R j*Real.cos ((j:ℝ)*t))=
      familyA r*(∑ k ∈ Finset.range (familyN r),rsNat r k*Real.cos ((carrier R k:ℝ)*t))+
      (∑ k ∈ Finset.range (familyN r),if rsNat r k= -1 then
        (2*Real.pi/(R:ℝ))*Real.cos ((carrier R k:ℝ)*t)*oddS R (t-Real.pi/2) else 0)+
      familyA r*Real.cos ((familyM r R:ℝ)*t) := by
  rw [family_cos_blocks]
  simp_rw [block_cos_formula]
  rw [Finset.sum_add_distrib]
  unfold carrier
  have hmain : (∑ k ∈ Finset.range (familyN r),rsNat r k*familyA r*
        Real.cos (((k*familyL R+familyC R:ℕ):ℝ)*t))=
      familyA r*∑ k ∈ Finset.range (familyN r),rsNat r k*
        Real.cos (((k*familyL R+familyC R:ℕ):ℝ)*t) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [hmain]

lemma carrier_bound (r R:ℕ)(t:ℝ):
    |∑ k ∈ Finset.range (familyN r),rsNat r k*Real.cos ((carrier R k:ℝ)*t)|≤
      Real.sqrt (2*(familyN r:ℝ)) := by
  unfold familyN
  rw [←Fin.sum_univ_eq_sum_range (fun k=>rsNat r k*Real.cos ((carrier R k:ℝ)*t)) (2^r)]
  simp only [rsNat_fin,Nat.cast_pow,Nat.cast_ofNat]
  have he(k:Fin (2^r)):((carrier R k.val:ℕ):ℝ)*t=(k.val:ℝ)*((familyL R:ℝ)*t)+(familyC R:ℝ)*t := by
    unfold carrier;push_cast;ring
  simp_rw [he]
  exact rs_cos_bound_shift r ((familyL R:ℝ)*t) ((familyC R:ℝ)*t)

def familyBound (r R:ℕ):ℝ :=
  familyA r*(Real.sqrt (2*(familyN r:ℝ))+1)+24*Real.pi*(familyN r:ℝ)/(R:ℝ)

/-- Uniform bound for the genuine even-target cosine coefficients. -/
theorem familyCoeff_sup (r R:ℕ)(hR:0<R)(t:ℝ):
    |∑ j ∈ Finset.range (familyM r R+1),familyCoeff r R j*Real.cos ((j:ℝ)*t)|≤
      familyBound r R := by
  have hRp:0<(R:ℝ) := by exact_mod_cast hR
  have ha := familyA_pos r
  have hconst:0≤2*Real.pi/(R:ℝ) := by positivity
  have hside:
      |∑ k ∈ Finset.range (familyN r),if rsNat r k= -1 then
        (2*Real.pi/(R:ℝ))*Real.cos ((carrier R k:ℝ)*t)*oddS R (t-Real.pi/2) else 0|≤
        24*Real.pi*(familyN r:ℝ)/(R:ℝ) := by
    calc
      _ ≤ ∑ k ∈ Finset.range (familyN r),|(if rsNat r k= -1 then
        (2*Real.pi/(R:ℝ))*Real.cos ((carrier R k:ℝ)*t)*oddS R (t-Real.pi/2) else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (familyN r),24*Real.pi/(R:ℝ) := by
        apply Finset.sum_le_sum
        intro k hk
        split_ifs with hs
        · rw [abs_mul,abs_mul,abs_of_nonneg hconst]
          calc
            _ ≤ ((2*Real.pi/(R:ℝ))*1)*12 := by
              apply mul_le_mul
              · exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hconst
              · exact oddS_bound R _
              · positivity
              · positivity
            _ = _ := by ring
        · rw [abs_zero];positivity
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range];ring
  rw [family_cos_formula]
  apply (abs_add_le _ _).trans
  apply le_trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_mul,abs_mul,abs_of_nonneg ha.le]
  have hb := mul_le_mul_of_nonneg_left (carrier_bound r R t) ha.le
  have hc := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one ((familyM r R:ℝ)*t)) ha.le
  unfold familyBound
  linarith

/-- Arbitrarily small targets, not a single finite-degree example. -/
theorem familyBound_arbitrarily_small (ε:ℝ)(hε:0<ε):
    ∃ r R:ℕ,0<R ∧ familyBound r R<ε := by
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (8*Real.pi^2/ε^2) (by norm_num : (1:ℝ)<2)
  let N:ℝ:= (familyN r:ℝ)
  have hN:1≤N := by
    have hh := familyN_pos r
    dsimp [N];exact_mod_cast (show 1≤familyN r by omega)
  have hNp:0<N:=by linarith
  have hrN:8*Real.pi^2/ε^2<N := by
    simpa [N,familyN] using hr
  have hr2:8*Real.pi^2<N*ε^2 := (div_lt_iff₀ (by positivity : 0<ε^2)).mp hrN
  have hs0:0≤Real.sqrt (2*N):=Real.sqrt_nonneg _
  have hsq:Real.sqrt (2*N)^2=2*N := Real.sq_sqrt (by positivity)
  have hs1:1≤Real.sqrt (2*N) := by
    by_contra hn
    have hn':Real.sqrt (2*N)<1:=lt_of_not_ge hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn'.le) (add_nonneg hs0 (by norm_num : (0:ℝ)≤1))]
  have hpi:=Real.pi_pos
  have hmul:8*Real.pi^2*N<N^2*ε^2 := by
    have hh:=mul_lt_mul_of_pos_right hr2 hNp
    nlinarith
  have hcompare:2*Real.pi*Real.sqrt (2*N)<N*ε := by
    by_contra hn
    have hn':N*ε≤2*Real.pi*Real.sqrt (2*N):=le_of_not_gt hn
    have hh:=mul_le_mul hn' hn' (by positivity : 0≤N*ε) (by positivity : 0≤2*Real.pi*Real.sqrt (2*N))
    nlinarith [show (2*Real.pi*Real.sqrt (2*N))*(2*Real.pi*Real.sqrt (2*N))=8*Real.pi^2*N by
      calc
        _ =4*Real.pi^2*Real.sqrt (2*N)^2 := by ring
        _ =_ := by rw [hsq];ring]
  have hmain:familyA r*(Real.sqrt (2*N)+1)<ε/2 := by
    change Real.pi/(2*N+2)*(Real.sqrt (2*N)+1)<ε/2
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity : 0<2*N+2)).mpr
    have h₁:=mul_le_mul_of_nonneg_left hs1 hpi.le
    nlinarith
  obtain ⟨R,hR⟩:=exists_nat_gt (1+48*Real.pi*N/ε)
  have haux:0≤48*Real.pi*N/ε:=by positivity
  have hRp:0<(R:ℝ) := by linarith
  have hRn:0<R:=by exact_mod_cast hRp
  have hrest:24*Real.pi*N/(R:ℝ)<ε/2 := by
    apply (div_lt_iff₀ hRp).mpr
    have hh:48*Real.pi*N/ε<(R:ℝ) := by linarith
    have hh':48*Real.pi*N<(R:ℝ)*ε := (div_lt_iff₀ hε).mp hh
    nlinarith
  refine ⟨r,R,hRn,?_⟩
  change familyA r*(Real.sqrt (2*N)+1)+24*Real.pi*N/(R:ℝ)<ε
  linarith

#print axioms A38.blockCoeff_center
#print axioms A38.familyCoeff_block
#print axioms A38.familyCoeff_sup
#print axioms A38.familyBound_arbitrarily_small

