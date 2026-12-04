module
public import F19Proof.PaddedPackets
public import F19Proof.Localization
public import Mathlib.Basic.Complex.BigOperators
@[expose] public section
namespace F19
noncomputable section
open MeasureTheory Complex Finset Set
open scoped BigOperators ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 600000

def pairH (n:ℕ)(p:PIndex):Phase (n+3)→ℂ:=fun r=>
  crossWigner (paddedPacket n p.1) (paddedPacket n p.2) r
def pairG (n:ℕ)(R:ℝ)(p:PIndex):Phase (n+3)→ℝ:=fun r=>
  (if p.1=p.2 then 1 else 2)*
    (crossWigner (movedPacket n R p.1) (movedPacket n R p.2) r).re

def pairMid (n:ℕ)(R:ℝ)(p:PIndex):Phase (n+3):=
    phaseShift (center (shiftR n R p.1) (shiftR n R p.2))

def midpoint (R:ℝ)(p:PIndex):ℝ:=R*((3:ℝ)^p.1.val+3^p.2.val)/2
def frequency (R:ℝ)(p:PIndex):ℝ:=R*((3:ℝ)^p.1.val-3^p.2.val)

theorem pairH_continuous (n:ℕ)(p:PIndex):Continuous (pairH n p):=
  padded_cross_cont n p.1 p.2

theorem pairH_integrable (n:ℕ)(p:PIndex):Integrable (pairH n p):=
  padded_cross_int n p.1 p.2

theorem pairH_norm (n:ℕ)(p:PIndex):
    (∫r,‖pairH n p r‖)=Cpacket (angle p.2-angle p.1)^3:=
  padded_crossNorm n p.1 p.2

theorem pairG_integrable (n:ℕ)(R:ℝ)(p:PIndex):Integrable (pairG n R p):=
  (moved_cross_int n R p.1 p.2).re.const_mul _

theorem pairMid_coord (n:ℕ)(R:ℝ)(p:PIndex):
    (pairMid n R p (0:Fin (n+3))).1=midpoint R p:=by
  simp [pairMid,phaseShift,phaseOf,center,shiftR,midpoint,Pi.smul_apply,smul_eq_mul]
  ring

theorem pairMid_mom (n:ℕ)(R:ℝ)(p:PIndex):
    (pairMid n R p (0:Fin (n+3))).2=0:=rfl

theorem shift_dot (n:ℕ)(R:ℝ)(p:PIndex)(r:Phase (n+3)):
    realDot (momentum r) (shiftR n R p.1-shiftR n R p.2)=
      frequency R p*(r (0:Fin (n+3))).2:=by
  unfold realDot frequency
  have h (i:Fin (n+3)):momentum r i*(shiftR n R p.1-shiftR n R p.2) i=
      if i=0 then (r i).2*(R*(3:ℝ)^p.1.val-R*3^p.2.val) else 0:=by
    by_cases hi:i=0 <;> simp [momentum,shiftR,hi,Pi.sub_apply]
  simp_rw [h]
  simp
  ring

theorem moved_pair_formula (n:ℕ)(R:ℝ)(p:PIndex)(r:Phase (n+3)):
    crossWigner (movedPacket n R p.1) (movedPacket n R p.2) r=
      rot (frequency R p*(r (0:Fin (n+3))).2)*pairH n p (r-pairMid n R p):=by
  unfold movedPacket
  rw [cross_translate]
  unfold oscillation rot pairMid pairH
  rw [shift_dot]
  congr 1; congr 1; ring

theorem pairG_bound (n:ℕ)(R:ℝ)(p:PIndex)(r:Phase (n+3)):
    ‖pairG n R p r‖≤2*‖pairH n p (r-pairMid n R p)‖:=by
  unfold pairG
  rw [moved_pair_formula]
  have h:=abs_re_rot_le (frequency R p*(r (0:Fin (n+3))).2)
    (pairH n p (r-pairMid n R p))
  by_cases he:p.1=p.2
  · simp only [he,ite_true,one_mul,Real.norm_eq_abs]
    exact h.trans (by nlinarith [norm_nonneg (pairH n p (r-pairMid n R p))])
  · simp only [he,ite_false,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤2)]
    exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem pairG_off_abs (n:ℕ)(R:ℝ)(p:PIndex)(hp:p.1≠p.2)(r:Phase (n+3)):
    ‖pairG n R p r‖=2*oscAbs (pairH n p) 0 (frequency R p) 0 (r-pairMid n R p):=by
  unfold pairG
  rw [moved_pair_formula]
  simp [hp,Real.norm_eq_abs,abs_mul,oscAbs,Pi.sub_apply,pairMid_mom]

theorem pairG_off_mass (n:ℕ)(R:ℝ)(p:PIndex)(hp:p.1≠p.2):
    (∫r,‖pairG n R p r‖)=
      2*(∫r,oscAbs (pairH n p) 0 (frequency R p) 0 r):=by
  simp_rw [pairG_off_abs n R p hp,integral_const_mul,sub_eq_add_neg]
  rw [integral_add_right_eq_self (oscAbs (pairH n p) 0 (frequency R p) 0)]

theorem upper_sum_symmetric (A:Fin 12→Fin 12→ℝ)(hs:∀i j,A i j=A j i):
    (∑i,∑j,A i j)=∑p∈upperPairs,(if p.1=p.2 then 1 else 2)*A p.1 p.2:=by
  unfold upperPairs
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  let U (i j:Fin 12):ℝ:=if i ≤ j then A i j else 0
  let L (i j:Fin 12):ℝ:=if j < i then A i j else 0
  have hd (i j:Fin 12):A i j=U i j+L i j:=by
    by_cases h:i ≤ j
    · simp [U,L,h,not_lt_of_ge h]
    · simp [U,L,h,lt_of_not_ge h]
  have hL:(∑i,∑j,L i j)=∑i,∑j,if i < j then A i j else 0:=by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i hi
    apply Finset.sum_congr rfl; intro j hj
    unfold L; rw [hs j i]
  calc
    _=∑i,∑j,(U i j+L i j):=by
      exact Finset.sum_congr rfl (fun i hi=>Finset.sum_congr rfl (fun j hj=>hd i j))
    _=(∑i,∑j,U i j)+(∑i,∑j,L i j):=by simp [Finset.sum_add_distrib]
    _=(∑i,∑j,U i j)+(∑i,∑j,if i < j then A i j else 0):=by rw [hL]
    _=∑i,∑j,(U i j+(if i < j then A i j else 0)):=by simp [Finset.sum_add_distrib]
    _=_:=by
      apply Finset.sum_congr rfl; intro i hi
      apply Finset.sum_congr rfl; intro j hj
      rcases lt_trichotomy i j with h|h|h
      · simp [U,h,h.le,h.ne]; ring
      · subst j; simp [U]
      · simp [U,h,not_le_of_gt h,not_lt_of_ge h.le]

theorem sum_wigner_real_group (n:ℕ)(R:ℝ)(r:Phase (n+3)):
    (crossWigner (sumPacket n R) (sumPacket n R) r).re=
      ∑p∈upperPairs,pairG n R p r:=by
  unfold sumPacket
  rw [cross_sum _ (moved_sq n R)]
  simp_rw [Complex.re_sum]
  apply upper_sum_symmetric
  intro i j
  have he:=congrArg Complex.re (cross_conj (movedPacket n R i) (movedPacket n R j) r)
  simpa [Complex.star_def] using he

theorem sum_wigner_mass_dominates (n:ℕ)(R:ℝ):
    (∫r,‖∑p∈upperPairs,pairG n R p r‖)≤wignerNorm (sumPacket n R):=by
  unfold wignerNorm
  apply integral_mono (integrable_finsetSum upperPairs (fun p hp=>pairG_integrable n R p)).norm
    (sum_cross_int n R).norm
  intro r
  change ‖∑ p∈upperPairs,pairG n R p r‖≤‖crossWigner (sumPacket n R) (sumPacket n R) r‖
  rw [←sum_wigner_real_group,Real.norm_eq_abs]
  exact Complex.abs_re_le_norm _

end
end F19
