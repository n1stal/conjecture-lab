module
public import MonotoneRational
public import DouaiSubmittedProof
@[expose] public section
open Finset Set DouaiStellar DouaiStar DouaiSharp DouaiBarycentric Polynomial
namespace DouaiProblem
def inDimension(m:ℕ):Set ℝ:={r|∃V A:Finset (Fin (m+1)→ℤ),∃H:ℤ[X],ReflexiveData V A ∧ Numerator A H ∧ r=excess (m+1) H}
noncomputable def leastExcess(m:ℕ):ℝ:=sInf (inDimension m)
theorem dimension_exact (m:ℕ):inDimension m=dimensionValues m:=by
  ext r;constructor
  · rintro ⟨V,A,H,p,hH,rfl⟩
    let P:=toHV V A p
    have H':IsEhrhartNumerator P H:=(num_exact P H).mp hH
    exact ⟨P,excess_exact P H H'⟩
  · rintro ⟨P,rfl⟩
    exact ⟨P.vertices,P.normals,ehrhartStar P,exact_data P,(num_exact P _).mpr (ehrhartStar_spec _),(excess_exact P _ (ehrhartStar_spec _)).symm⟩
theorem least_excess_antitone:Antitone leastExcess:=by
  intro a b hab
  simpa only [leastExcess,dimension_exact] using douai_monotone hab
theorem least_excess_positive(m:ℕ):0<leastExcess m:=by
  unfold leastExcess
  cases m with
  | zero=>rw [dimension_exact,dimension_zero_values,csInf_singleton];norm_num
  | succ k=>
    rw [dimension_exact,dimension_succ_values]
    exact (by linarith [sharpConstant_decimal.1]:0<sharpConstant).trans_le (dim_lower k)
theorem least_excess_if_bounded
    (bounded:∀k:ℕ,∃B:ℕ,∀P:ReflexiveHV (Dim k),massZ (ehrhartStar P)≤(B:ℤ)) (m:ℕ):
    leastExcess m ∈ inDimension m ∧ ∃ q:ℚ, 0<q ∧ (q:ℝ)=leastExcess m:=by
  have pos:=least_excess_positive m
  unfold leastExcess at *
  rw [dimension_exact] at *
  have data:sInf (dimensionValues m)∈dimensionValues m ∧ ∃q:ℚ,(q:ℝ)=sInf (dimensionValues m):=by
    cases m with
    | zero=>rw [dimension_zero_values,csInf_singleton];exact ⟨rfl,(1:ℚ)/6,by norm_num⟩
    | succ k=>rw [dimension_succ_values];obtain ⟨B,h⟩:=bounded k;exact dim_attain_if_bound B h
  obtain ⟨mem,q,hq⟩:=data
  refine ⟨mem,q,?_,hq⟩
  exact_mod_cast (hq ▸ pos : (0:ℝ)<(q:ℝ))
end DouaiProblem
#print axioms DouaiProblem.least_excess_antitone
#print axioms DouaiProblem.least_excess_if_bounded
