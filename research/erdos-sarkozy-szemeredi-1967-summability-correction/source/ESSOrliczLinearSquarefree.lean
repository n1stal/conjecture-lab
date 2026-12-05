module
public import ESSOrliczGeoSum

@[expose] public section
namespace ESS1967
open Finset BenkoskiErdos1974
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 300000

/-- Uniform linear estimate for arbitrary positive integer parameters, on
every finite set of actual cutoffs, for squarefree primitive sets. -/
theorem orlicz_linear_squarefree (c:ℝ) (hc:0<c):
    ∃D:ℝ,0<D ∧ ∀(x:ℕ→ℝ) (hx:∀i,100<x i) (hg:orliczSeparated c x)
      (A:Set ℕ) (hA:PrimitiveSquarefree A) (I:Finset ℕ) (r:ℕ→ℕ),
      (∀i∈I,8≤r i) →
      (∑i∈I,normalizedBelowReal A (x i)/((r i:ℝ)+3))≤
        D+D*(∑i∈I,orliczGaussianErr (r i)):=by
  obtain ⟨C,hC,hpoint⟩:=orlicz_global_point c hc
  let G:=orliczGeoConstant c
  have hG:0<G:=orliczGeoConstant_pos hc
  let D:=C*(2+G)
  have hD:0<D:=by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro x hx hg A hA I r hr
  have hm:=orlicz_seq_mono hc hx hg
  have hshadow:(∑i∈I,orliczShadowProb A x i)≤1:=
    orlicz_shadows_finset_le_one hA (fun i=>orliczPrimePrefix (x i))
      (fun i=>orliczPrimePrefix (orliczPrev x i)) I
      (fun i _=>orlicz_prefix_mono (orlicz_prev_le hx hm i))
      (fun i _=>orlicz_prefix_prime (x i))
      (fun i _ j _ hij=>orlicz_prefix_mono (orlicz_prev_ge_old hm hij))
  have hgeo:=orlicz_geo_sum hc hx hg I
  change (∑i∈I,(Real.sqrt (prescribedL (x i)))⁻¹)≤G at hgeo
  have herr:0≤∑i∈I,orliczGaussianErr (r i):=
    Finset.sum_nonneg (fun i _=>by unfold orliczGaussianErr; positivity)
  have hsum:=Finset.sum_le_sum (s:=I) (fun i hi=>hpoint x hx hg A hA i (r i) (hr i hi))
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib] at hsum
  calc
    _≤C*((∑i∈I,orliczShadowProb A x i)+
        (∑i∈I,orliczGaussianErr (r i))+
        ∑i∈I,(Real.sqrt (prescribedL (x i)))⁻¹):=hsum
    _≤C*(1+G+(∑i∈I,orliczGaussianErr (r i))):=
      mul_le_mul_of_nonneg_left (by linarith) hC.le
    _≤D+D*(∑i∈I,orliczGaussianErr (r i)):=by
      dsimp [D]
      nlinarith [mul_nonneg hG.le herr,mul_nonneg hC.le herr,
        mul_nonneg hC.le (mul_nonneg hG.le herr)]

#print axioms orlicz_linear_squarefree
end
end ESS1967
