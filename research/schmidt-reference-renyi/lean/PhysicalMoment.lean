module
public import PhysicalPauli


/-! The literal Pauli Rényi formula and the integer-order sorting consequence. -/
@[expose] public section
noncomputable section
namespace E27
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

def actualMoment {n}(f:H n→ℝ)(r:ℝ):ℝ:=
  ∑a:H n,∑b:H n,∑c:H n,∑d:H n,‖correlation f a b c d‖^r

def absWalshMoment {n}(f:H n→ℝ)(r:ℝ):ℝ:=∑a:H n,∑h:H n,|walshAF f a h|^r

/-- Exact formula with no missing multiplicity of local Pauli labels. -/
theorem actualMoment_walsh {n}(f:H n→ℝ)(hs:0<normSq f)(r:ℝ)(hr:0<r):
    actualMoment f r=(Fintype.card (H n):ℝ)*absWalshMoment f r/(normSq f)^r:=by
  classical
  unfold actualMoment absWalshMoment
  simp_rw[correlation_abs f hs]
  have hz:∀a b c d:H n, (if a=c then |walshAF f a (b+d)|/normSq f else 0)^r=
      if c=a then |walshAF f a (b+d)|^r/(normSq f)^r else 0:=by
    intro a b c d
    by_cases h:c=a
    · simp[h,Real.div_rpow (abs_nonneg _) hs.le]
    · simp[h,Ne.symm h,Real.zero_rpow hr.ne']
  simp_rw[hz]
  have hsums (a b:H n):
      (∑c:H n,∑d:H n,if c=a then |walshAF f a (b+d)|^r/(normSq f)^r else 0)=
        ∑d:H n,|walshAF f a (b+d)|^r/(normSq f)^r:=by
    rw[Finset.sum_comm]
    simp
  simp_rw[hsums,←Finset.sum_div]
  have he (a b:H n): (∑d:H n,|walshAF f a (b+d)|^r)=∑h:H n,|walshAF f a h|^r:=
    Equiv.sum_comp (Equiv.addLeft b) (fun h=>|walshAF f a h|^r)
  simp_rw[he]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw[Finset.mul_sum]

lemma absWalshMoment_pos {n}(f:H n→ℝ)(hs:0<normSq f)(r:ℝ):0<absWalshMoment f r:=by
  classical
  have h00:walshAF f 0 0=normSq f:=by simp[walshAF,normSq,pow_two]
  have h0 : 0 < |walshAF f 0 0|^r:=by rw[h00,abs_of_pos hs]; exact Real.rpow_pos_of_pos hs _
  exact h0.trans_le ((Finset.single_le_sum (fun h _=>Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ (0:H n))).trans
    (Finset.single_le_sum (fun a _=>Finset.sum_nonneg (fun h _=>Real.rpow_nonneg (abs_nonneg _) _)) (Finset.mem_univ (0:H n))))

lemma absMoment_even {n}(f:H n→ℝ)(m:ℕ):
    absWalshMoment f (2*(m:ℝ))=powerMoment f (2*m):=by
  unfold absWalshMoment powerMoment
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro h _
  have he:2*(m:ℝ)=((2*m:ℕ):ℝ):=by push_cast; ring
  rw[he,Real.rpow_natCast,pow_mul,pow_mul,sq_abs]

/-- Literal Pauli stabilizer Rényi entropy of the actual 2n-qubit state. -/
def stabilizerRenyi {n}(f:H n→ℝ)(α:ℝ):ℝ:=
  (Real.log (actualMoment f (2*α)/(Fintype.card (H n):ℝ)^2)/Real.log 2)/(1-α)

lemma normSq_permute {n}(f:H n→ℝ)(p:Equiv.Perm (H n)):normSq (f∘p)=normSq f:=
  Equiv.sum_comp p (fun x=>f x^2)

#print axioms actualMoment_walsh
#print axioms absWalshMoment_pos
end E27
end
