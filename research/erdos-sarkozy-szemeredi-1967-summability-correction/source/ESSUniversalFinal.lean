module
public import ESSUniversalFamily
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section
namespace ESS1967
open Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 500000

/-- Every actual prescribed unbounded sequence of real cutoffs above 100
has a single infinite ordinary primitive squarefree set with divergent
first-power normalized reciprocal series. No spacing can guarantee the
printed first-power conclusion of the 1967 Theorem 2. -/
theorem ess1967_every_unbounded_prescribed_false (x:ℕ→ℝ)
    (hx:∀i,100<x i)(hu:UniversalCutoffUnbounded x) :
    ∃A:Set ℕ,A.Infinite ∧ PrimitiveSquarefree A ∧
      ¬Summable (fun i=>normalizedBelowReal A (x i)) := by
  let h:UniversalHyp x:=⟨hx,hu⟩
  let A:=universalGlobalA h
  refine ⟨A,universal_global_infinite h,universal_global_primitive h,?_⟩
  intro hsum
  let f:=fun i=>normalizedBelowReal A (x i)
  let idx:=fun n=>(universalSelected h n).idx
  let q:=fun n=>(universalSelected h n).q
  have hinj:Function.Injective idx:=(universalSelected_idx_strict h).injective
  obtain ⟨N,hN⟩:=universalPoint_sum_unbounded h ((∑'i,f i)*universalNormDen)
  let I:=(range N).image idx
  have hs:(∑i∈I,f i)≤∑'i,f i:=
    hsum.sum_le_tsum _ (fun i _=>prescribed_normalized_nonneg (by linarith only [hx i]) A)
  have hlow:(∑n∈range N,q n/universalNormDen)≤∑i∈I,f i:=by
    dsimp [I]
    rw [Finset.sum_image hinj.injOn]
    exact Finset.sum_le_sum (fun n _=>universal_normalized_lower h n)
  simp_rw [div_eq_mul_inv] at hlow
  rw [←Finset.sum_mul,←div_eq_mul_inv] at hlow
  apply (not_lt_of_ge (hlow.trans hs))
  exact (lt_div_iff₀ universalNormDen_pos).2 hN

def universalGeoCutoff (c:ℝ)(i:ℕ):ℝ :=
  Real.exp (Real.exp (100*(c+2)^i))

lemma universalGeo_L (c:ℝ)(i:ℕ):
    prescribedL (universalGeoCutoff c i)=100*(c+2)^i := by
  unfold prescribedL universalGeoCutoff
  rw [Real.log_exp,Real.log_exp]

lemma universalGeo_large {c:ℝ}(hc:0≤c)(i:ℕ):100<universalGeoCutoff c i := by
  have hpow:1≤(c+2)^i:=one_le_pow₀ (by linarith only [hc])
  have h1:101≤Real.exp (100*(c+2)^i):=by
    have hh:=Real.add_one_le_exp (100*(c+2)^i)
    linarith only [hpow,hh]
  have h2:=Real.add_one_le_exp (Real.exp (100*(c+2)^i))
  unfold universalGeoCutoff
  linarith only [h1,h2]

lemma universalGeo_unbounded {c:ℝ}(hc:0≤c):
    UniversalCutoffUnbounded (universalGeoCutoff c) := by
  intro B
  obtain ⟨i,hi⟩:=exists_nat_gt B
  refine ⟨i,?_⟩
  have h2:(2:ℝ)^i≤(c+2)^i:=pow_le_pow_left₀ (by norm_num) (by linarith only [hc]) _
  have hin:(i:ℝ)<(2:ℝ)^i:=by exact_mod_cast (show i<2^i from Nat.lt_two_pow_self)
  have hbase:(i:ℝ)≤100*(c+2)^i:=by
    nlinarith only [hin,h2,show 0≤(2:ℝ)^i by positivity]
  unfold universalGeoCutoff
  have h1:=Real.add_one_le_exp (100*(c+2)^i)
  have h3:=Real.add_one_le_exp (Real.exp (100*(c+2)^i))
  linarith only [hi,hbase,h1,h3]

/-- Literal counterexample to the historical positive Theorem 2 of
Erdős--Sárközy--Szemerédi (1967), printed p.15, with each proposed
geometric separation constant. This does not refute their Theorem 1. -/
theorem erdos_sarkozy_szemeredi_1967_theorem2_false (c:ℝ)(hc:0≤c):
    ∃A:Set ℕ,∃x:ℕ→ℝ,A.Infinite ∧ PrimitiveSquarefree A ∧ StrictMono x ∧
      (∀i,100<x i) ∧ (∀i,(1+c)*prescribedL (x i)<prescribedL (x (i+1))) ∧
      ¬Summable (fun i=>Real.sqrt (Real.log (Real.log (x i))) / Real.log (x i) *
        ∑a∈((Finset.range ⌈x i⌉₊).filter fun a=>a∈A),(a:ℝ)⁻¹) := by
  let x:=universalGeoCutoff c
  have hx:∀i,100<x i:=universalGeo_large hc
  obtain ⟨A,hi,hp,hs⟩:=ess1967_every_unbounded_prescribed_false x hx (universalGeo_unbounded hc)
  have hspace:∀i,(1+c)*prescribedL (x i)<prescribedL (x (i+1)) := by
    intro i
    dsimp [x]
    rw [universalGeo_L,universalGeo_L,pow_succ]
    have hpos:0<100*(c+2)^i:=by
      apply mul_pos (by norm_num)
      exact pow_pos (by linarith only [hc]) _
    nlinarith only [hpos]
  have hstrict:StrictMono x:=by
    apply strictMono_nat_of_lt_succ
    intro i
    by_contra! hnot
    have hm:=prescribedL_mono (by linarith only [hx (i+1)]) hnot
    have hpos:0<prescribedL (x i):=by
      dsimp [x]
      rw [universalGeo_L]
      exact mul_pos (by norm_num) (pow_pos (by linarith only [hc]) _)
    have hh:=hspace i
    have hn:=mul_nonneg hc hpos.le
    nlinarith only [hm,hh,hn]
  exact ⟨A,x,hi,hp,hstrict,hx,hspace,hs⟩

#print axioms ess1967_every_unbounded_prescribed_false
#print axioms erdos_sarkozy_szemeredi_1967_theorem2_false

end
end ESS1967
