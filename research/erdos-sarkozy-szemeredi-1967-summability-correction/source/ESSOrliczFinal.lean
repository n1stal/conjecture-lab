module
public import ESSOrliczScalar
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section
namespace ESS1967
open Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 350000

/-- Uniform bound for the optimal corrected gauge on any finite subset of
a geometrically separated sequence of actual real cutoffs. -/
theorem ess1967_corrected_orlicz_finite (c:ℝ) (hc:0<c):
    ∃C:ℝ,0<C ∧ ∀(x:ℕ→ℝ) (hx:∀i,100<x i) (hg:orliczSeparated c x)
      (A:Set ℕ) (hA:PrimitiveA A) (I:Finset ℕ),
      (∑i∈I,correctedOrlicz (normalizedBelowReal A (x i)))≤C:=by
  obtain ⟨D,hD,hlin⟩:=orlicz_linear_general c hc
  let K:=16*(D+1)+4
  have hK:0<K:=by dsimp [K]; positivity
  refine ⟨2*K*D,by positivity,?_⟩
  intro x hx hg A hA I
  let b:ℕ→ℝ:=fun i=>normalizedBelowReal A (x i)
  let J:=I.filter (fun i=>0<b i)
  let r:ℕ→ℕ:=fun i=>orliczTailParam D (b i)
  let q:ℕ→ℝ:=fun i=>b i/((r i:ℝ)+3)
  have hJ:J⊆I:=Finset.filter_subset _ _
  have hb:∀i,0≤b i:=fun i=>prescribed_normalized_nonneg (by linarith [hx i]) A
  have hp:∀i∈J,0<b i:=fun i hi=>(Finset.mem_filter.mp hi).2
  have ht:∀i∈J,8≤r i ∧
      D*orliczGaussianErr (r i)≤q i/2 ∧
      correctedOrlicz (b i)≤K*q i:=fun i hi=>orlicz_tail_param hD (hp i hi)
  have he:(∑i∈I,correctedOrlicz (b i))=∑i∈J,correctedOrlicz (b i):=by
    symm
    apply Finset.sum_subset hJ
    intro i hi hn
    have hh:¬0<b i:=fun h=>hn (Finset.mem_filter.mpr ⟨hi,h⟩)
    simp [correctedOrlicz,hh]
  have hs:=hlin x hx hg A hA J r (fun i hi=>(ht i hi).1)
  change (∑i∈J,q i)≤D+D*(∑i∈J,orliczGaussianErr (r i)) at hs
  have herr:D*(∑i∈J,orliczGaussianErr (r i))≤(∑i∈J,q i)/2:=by
    rw [Finset.mul_sum,Finset.sum_div]
    exact Finset.sum_le_sum (fun i hi=>(ht i hi).2.1)
  have hq:(∑i∈J,q i)≤2*D:=by linarith
  change (∑i∈I,correctedOrlicz (b i))≤2*K*D
  rw [he]
  calc
    _≤∑i∈J,K*q i:=Finset.sum_le_sum (fun i hi=>(ht i hi).2.2)
    _=K*(∑i∈J,q i):=by rw [Finset.mul_sum]
    _≤2*K*D:=by have h:=mul_le_mul_of_nonneg_left hq hK.le; linarith

/-- The corrected positive uniform theorem: for every c>0, every actual
primitive family of positive natural numbers and every sequence of real
cutoffs x_i>100 with log log x_{i+1}≥(1+c) log log x_i, the corrected
series converges.  The bound depends only on c, not on the primitive
family or the prescribed sequence. -/
theorem ess1967_corrected_orlicz_summable (c:ℝ) (hc:0<c):
    ∃C:ℝ,0<C ∧ ∀(x:ℕ→ℝ) (hx:∀i,100<x i) (hg:orliczSeparated c x)
      (A:Set ℕ) (hA:PrimitiveA A),
      Summable (fun i=>correctedOrlicz (normalizedBelowReal A (x i))) ∧
      (∑'i,correctedOrlicz (normalizedBelowReal A (x i)))≤C:=by
  obtain ⟨C,hC,hfin⟩:=ess1967_corrected_orlicz_finite c hc
  refine ⟨C,hC,?_⟩
  intro x hx hg A hA
  have hn:0≤(fun i=>correctedOrlicz (normalizedBelowReal A (x i))):=
    fun i=>correctedOrlicz_nonneg _
  exact ⟨summable_of_sum_le hn (hfin x hx hg A hA),
    Real.tsum_le_of_sum_le hn (hfin x hx hg A hA)⟩

#print axioms ess1967_corrected_orlicz_finite
#print axioms ess1967_corrected_orlicz_summable
end
end ESS1967
