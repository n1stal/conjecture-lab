import EntropyGramWF
import EntropyCouplingCIDWF
open scoped BigOperators
open Real
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
namespace FranklEntropy
attribute [local instance] Classical.propDecidable

def recoveredFeature (k:ℕ)(x:ℝ):ℝ:=x*(1-x^(k+1))

/-- Actual full entropy-defect Gram series, including both endpoints. -/
theorem recoveredDefect_hasSum {x y:ℝ}(x0:0≤x)(x1:x≤1)(y0:0≤y)(y1:y≤1):
    HasSum (fun k=>gramWt k*recoveredFeature k x*recoveredFeature k y) (entropyDefect x y):=by
  rcases x0.eq_or_lt with h|h
  · subst x
    simp [recoveredFeature,entropyDefect]
  rcases x1.eq_or_lt with h'|h'
  · subst x
    simp [recoveredFeature,entropyDefect]
  rcases y0.eq_or_lt with g|g
  · subst y
    simp [recoveredFeature,entropyDefect]
  rcases y1.eq_or_lt with g'|g'
  · subst y
    simp [recoveredFeature,entropyDefect]
  have H:HasSum (fun k=>(x*y)*gramTerm x y k) ((x*y)*gramK x y):=
    (gramTerm_hasSum h h' g g').mul_left _
  rw [entropyDefect_eq_gram h g]
  convert H using 1
  funext k
  unfold recoveredFeature gramTerm
  ring

variable {A:Type}[Fintype A]

theorem defectWeighted_hasSum (R:Law (A×A))(x:A→ℝ)
    (x0:∀a,0≤x a)(x1:∀a,x a≤1):
    HasSum (fun k=>∑ab:A×A,R.mass ab*(gramWt k*recoveredFeature k (x ab.1)*
        recoveredFeature k (x ab.2)))
      (∑ab:A×A,R.mass ab*entropyDefect (x ab.1) (x ab.2)):=by
  exact hasSum_sum (fun ab _=>
    (recoveredDefect_hasSum (x0 ab.1) (x1 ab.1) (x0 ab.2) (x1 ab.2)).mul_left _)

theorem independent_gram (P:Law A)(f:A→ℝ)(c:ℝ):
    (∑ab:A×A,(independent P P).mass ab*(c*f ab.1*f ab.2))=
      c*(∑a:A,P.mass a*f a)^2:=by
  rw [Fintype.sum_prod_type,pow_two]
  unfold independent
  change (∑a:A,∑b:A,P.mass a*P.mass b*(c*f a*f b))=_
  rw [Finset.mul_sum]
  -- factor the two independent expectations
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Coherent shared-history defect never falls below the independently
sampled history defect. Every weight is nonnegative; this is an exact
consequence of the convergent Gram expansion and CID squares. -/
theorem recovered_CID_defect (R:Law (A×A))(hR:CID R)(x:A→ℝ)
    (x0:∀a,0≤x a)(x1:∀a,x a≤1):
    (∑ab:A×A,(independent (leftMarg R) (leftMarg R)).mass ab*
        entropyDefect (x ab.1) (x ab.2))≤
      ∑ab:A×A,R.mass ab*entropyDefect (x ab.1) (x ab.2):=by
  let P:=leftMarg R
  have hL:=defectWeighted_hasSum (independent P P) x x0 x1
  have hU:=defectWeighted_hasSum R x x0 x1
  have h(k:ℕ):
      (∑ab:A×A,(independent P P).mass ab*(gramWt k*recoveredFeature k (x ab.1)*recoveredFeature k (x ab.2)))≤
      ∑ab:A×A,R.mass ab*(gramWt k*recoveredFeature k (x ab.1)*recoveredFeature k (x ab.2)):=by
    rw [independent_gram P (fun a=>recoveredFeature k (x a)) (gramWt k)]
    have H:=mul_le_mul_of_nonneg_left (CID_product_ge R hR (fun a=>recoveredFeature k (x a)))
      (show 0≤gramWt k by unfold gramWt;positivity)
    change gramWt k*(∑a,P.mass a*recoveredFeature k (x a))^2≤_ at H
    refine H.trans_eq ?_
    rw [Fintype.sum_prod_type,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have H:=hL.summable.tsum_le_tsum h hU.summable
  rw [hL.tsum_eq,hU.tsum_eq] at H
  exact H

#print axioms recoveredDefect_hasSum
#print axioms recovered_CID_defect
end FranklEntropy
