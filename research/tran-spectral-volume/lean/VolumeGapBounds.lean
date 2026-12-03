module
public import VolumeScores
public import Mathlib.Data.Nat.Choose.Cast
@[expose] public section
open Finset Matrix Complex
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace AbsoluteVolume
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 2400000

def negCount(m:ℕ):ℕ:=m.choose 2
def posCount(m:ℕ):ℕ:=negCount m+m
def alpha(m:ℕ):ℝ:=(m-1)/2

theorem negCount_cast(m:ℕ):(negCount m:ℝ)=(m:ℝ)*((m:ℝ)-1)/2:=Nat.cast_choose_two ℝ m
theorem counts_sum(m:ℕ):negCount m+posCount m=m*m:=by
  apply Nat.cast_injective (R:=ℝ)
  simp only [Nat.cast_add,Nat.cast_mul,posCount,negCount_cast]
  ring

theorem negCount_pos {m:ℕ}(hm:2≤m):0<negCount m:=Nat.choose_pos hm

def gapH(m D j:ℕ):ℝ:=if j<negCount m then j else if j≤D-posCount m then negCount m else
    (D:ℝ)-(j:ℝ)-(m:ℝ)
def central(m D j:ℕ):Prop:=negCount m≤j∧j≤D-posCount m
instance centralDecidable(m D j:ℕ):Decidable (central m D j):=inferInstanceAs (Decidable (_∧_))
def gapTail(m D j:ℕ):ℝ:=if j<negCount m then j else if j≤D-posCount m then 0 else (D:ℝ)-j

def gapIndex{D:ℕ}(i:Fin (D-1)):ℕ:=i.val+1
def gapB(m D:ℕ)(g:Fin (D-1)→ℝ):ℝ:=∑i,gapH m D (gapIndex i)/(m:ℝ)*g i
def gapL(m D:ℕ)(g:Fin (D-1)→ℝ):ℝ:=∑i,if central m D (gapIndex i) then g i else 0
def gapM(m D:ℕ)(g:Fin (D-1)→ℝ):ℝ:=∑i,gapTail m D (gapIndex i)*g i

theorem gapIndex_pos {D:ℕ}(i:Fin (D-1)):0<gapIndex i:=Nat.succ_pos _
theorem gapIndex_lt {D:ℕ}(i:Fin (D-1)):gapIndex i<D:=by have hi:=i.isLt;dsimp [gapIndex];omega
theorem gapTail_nonneg {m D j:ℕ}(hj:j≤D):0≤gapTail m D j:=by
  unfold gapTail
  split
  · positivity
  · split
    · exact le_rfl
    · exact sub_nonneg.mpr (by exact_mod_cast hj)

theorem gapM_nonneg {m D:ℕ}(g:Fin (D-1)→ℝ)(hg:∀i,0≤g i):0≤gapM m D g:=by
  exact sum_nonneg fun i _=>mul_nonneg (gapTail_nonneg (gapIndex_lt i).le) (hg i)

theorem h_central_div {m D j:ℕ}(hm:2≤m)(h:central m D j):
    gapH m D j/(m:ℝ)=alpha m:=by
  have mp:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  rw [gapH,ite_eq_right (not_lt.mpr h.1),ite_eq_left h.2,negCount_cast,alpha]
  field_simp

variable {A B:Type*}[Fintype A][Fintype B][DecidableEq A][DecidableEq B]
theorem witness_gap_score (W P:Bipartite A B)(hh:W.IsHermitian)(hw:bp W)(ht:W.trace.re=1)
    (hp:P.PosSemidef)(hp1:P≤1)(hm:2≤Fintype.card A)
    {j:ℕ}(hT:P.trace.re=j)(hj:j≤Fintype.card (A×B)):
    let m:=Fintype.card A
    let D:=Fintype.card (A×B)
    let d:ℝ:=(m:ℝ)-traceNormHerm W hh
    (-(W*P).trace.re≤gapH m D j/(m:ℝ)+4*(m:ℝ)*Real.sqrt d*gapTail m D j-
       (if central m D j then d/2 else 0)):=by
  dsimp
  let m:=Fintype.card A
  let D:=Fintype.card (A×B)
  let d:ℝ:=(m:ℝ)-traceNormHerm W hh
  have mp:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  have d0:0≤d:=sub_nonneg.mpr (blockPositive_norm_stability W hh hw ht hm).1
  have stab:‖W‖≤1/(m:ℝ)+4*(m:ℝ)*Real.sqrt d:=(blockPositive_norm_stability W hh hw ht hm).2
  change -(W*P).trace.re≤gapH m D j/(m:ℝ)+4*(m:ℝ)*Real.sqrt d*gapTail m D j-
       (if central m D j then d/2 else 0)
  by_cases h:j<negCount m
  · have hc:¬central m D j:=by intro e;exact (not_lt.mpr e.1) h
    rw [gapH,gapTail,ite_eq_left h,ite_eq_left h,ite_eq_right hc,sub_zero]
    have b:-(W*P).trace.re≤‖W‖*(j:ℝ):=by simpa only [hT] using (trace_pair_upper W P hh hp hp1).2
    apply b.trans
    have e:=mul_le_mul_of_nonneg_right stab (by positivity:(0:ℝ)≤j)
    calc
      _≤(1/(m:ℝ)+4*(m:ℝ)*Real.sqrt d)*(j:ℝ):=e
      _=_:=by ring
  by_cases hc:j≤D-posCount m
  · have hc':central m D j:=⟨not_lt.mp h,hc⟩
    rw [h_central_div hm hc',gapTail,ite_eq_right h,ite_eq_left hc,ite_eq_left hc',mul_zero,add_zero,alpha]
    have b:=trace_pair_negative_mass W P hh hp hp1
    rw [ht] at b
    dsimp [d];linarith
  · have hc':¬central m D j:=fun e=>hc e.2
    rw [gapH,gapTail,ite_eq_right h,ite_eq_right h,ite_eq_right hc,ite_eq_right hc,ite_eq_right hc',sub_zero]
    have b:=trace_pair_complement W P hh hp hp1
    rw [ht,hT] at b
    change -(W*P).trace.re≤‖W‖*((D:ℝ)-j)-1 at b
    apply b.trans
    have e:=mul_le_mul_of_nonneg_right stab (show 0≤(D:ℝ)-j by
      apply sub_nonneg.mpr;exact_mod_cast hj)
    calc
      _≤(1/(m:ℝ)+4*(m:ℝ)*Real.sqrt d)*((D:ℝ)-j)-1:=sub_le_sub_right e _
      _=_:=by field_simp;ring

theorem correction_square {m L M d:ℝ}(hL:0<L)(hd:0≤d):
    0≤8*m^2*M^2/L+L*d/2-4*m*M*Real.sqrt d:=by
  have hs:=mul_nonneg (show 0≤L/2 by positivity) (sq_nonneg (Real.sqrt d-4*m*M/L))
  have e:L/2*(Real.sqrt d-4*m*M/L)^2=8*m^2*M^2/L+L*d/2-4*m*M*Real.sqrt d:=by
    rw [sub_sq,Real.sq_sqrt hd]
    field_simp
    ring
  exact e ▸ hs

/-- Every unitary spectral step decomposition above the second-order shell
is nonnegative on every normalized physical block-positive witness. -/
theorem normalized_gap_pair (W:Bipartite A B)(hh:W.IsHermitian)(hw:bp W)(ht:W.trace.re=1)
    (hm:2≤Fintype.card A)(b:ℝ)
    (g:Fin (Fintype.card (A×B)-1)→ℝ)
    (hg:∀i,0≤g i)
    (P:Fin (Fintype.card (A×B)-1)→Bipartite A B)
    (hp:∀i,(P i).PosSemidef)(hp1:∀i,P i≤1)(hT:∀i,(P i).trace.re=gapIndex i)
    (hL:0<gapL (Fintype.card A) (Fintype.card (A×B)) g)
    (hb:gapB (Fintype.card A) (Fintype.card (A×B)) g+
      8*(Fintype.card A:ℝ)^2*gapM (Fintype.card A) (Fintype.card (A×B)) g^2/
        gapL (Fintype.card A) (Fintype.card (A×B)) g≤b):
    0≤(W*(b • (1:Bipartite A B)+∑i,g i • P i)).trace.re:=by
  let m:=Fintype.card A
  let D:=Fintype.card (A×B)
  let d:ℝ:=(m:ℝ)-traceNormHerm W hh
  let B0:=gapB m D g
  let L:=gapL m D g
  let M:=gapM m D g
  have d0:0≤d:=sub_nonneg.mpr (blockPositive_norm_stability W hh hw ht hm).1
  have e:(W*(b • (1:Bipartite A B)+∑i,g i • P i)).trace.re=
      b+∑i,g i*(W*P i).trace.re:=by
    simp [Matrix.mul_add,Matrix.mul_sum,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_add,
      Matrix.trace_smul,Matrix.trace_sum,Complex.add_re,Complex.smul_re,Complex.re_sum,ht]
  have point(i:Fin (D-1)): g i*(-(W*P i).trace.re)≤
      g i*gapH m D (gapIndex i)/(m:ℝ)+4*(m:ℝ)*Real.sqrt d*(gapTail m D (gapIndex i)*g i)-
      d/2*(if central m D (gapIndex i) then g i else 0):=by
    have v:=witness_gap_score W (P i) hh hw ht (hp i) (hp1 i) hm (hT i) (gapIndex_lt i).le
    change -(W*P i).trace.re≤gapH m D (gapIndex i)/(m:ℝ)+4*(m:ℝ)*Real.sqrt d*gapTail m D (gapIndex i)-
      (if central m D (gapIndex i) then d/2 else 0) at v
    have z:=mul_le_mul_of_nonneg_left v (hg i)
    refine z.trans_eq ?_
    by_cases e:central m D (gapIndex i)
    · rw [ite_eq_left e,ite_eq_left e];ring
    · rw [ite_eq_right e,ite_eq_right e];ring
  have hsum:-(∑i,g i*(W*P i).trace.re)≤B0+4*(m:ℝ)*Real.sqrt d*M-d/2*L:=by
    rw [←Finset.sum_neg_distrib]
    have v:=sum_le_sum (s:=univ) fun i _=>point i
    simp only [mul_neg,sum_sub_distrib,sum_add_distrib,←Finset.mul_sum] at v
    have e:(∑i,g i*gapH m D (gapIndex i)/(m:ℝ))=B0:=by
      unfold B0 gapB;apply sum_congr rfl;intro i _;ring
    rw [e] at v
    exact v
  rw [e]
  have cs:=correction_square (m:=(m:ℝ)) (M:=M) (d:=d) (L:=L) hL d0
  change B0+8*(m:ℝ)^2*M^2/L≤b at hb
  linarith

#print axioms counts_sum
#print axioms witness_gap_score
#print axioms normalized_gap_pair
end
end AbsoluteVolume
