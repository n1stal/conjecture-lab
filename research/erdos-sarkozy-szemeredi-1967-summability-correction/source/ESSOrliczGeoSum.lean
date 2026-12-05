module
public import ESSOrliczGlobalPoint
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section
namespace ESS1967
open Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 300000

def orliczGeoConstant (c:ℝ):ℝ:=(1-(Real.sqrt (1+c))⁻¹)⁻¹

lemma orliczGeoConstant_pos {c:ℝ}(hc:0<c):0<orliczGeoConstant c:=by
  unfold orliczGeoConstant
  have h:1<Real.sqrt (1+c):=by
    calc
      1 = Real.sqrt (1:ℝ) := Real.sqrt_one.symm
      _ < Real.sqrt (1+c) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hs: (Real.sqrt (1+c))⁻¹<1:=by
    rw [←one_div]
    exact (div_lt_one (by linarith)).2 h
  exact inv_pos.mpr (by linarith)

/-- Finite uniform sum of inverse square roots of the log-log cutoffs. -/
theorem orlicz_geo_sum {c:ℝ}(hc:0<c){x:ℕ→ℝ}(hx:∀i,100<x i)
    (hg:orliczSeparated c x) (I:Finset ℕ):
    (∑i∈I,(Real.sqrt (prescribedL (x i)))⁻¹)≤orliczGeoConstant c:=by
  let a:=Real.sqrt (1+c)
  let q:=a⁻¹
  have ha:1<a:=by
    dsimp [a]
    calc
      1 = Real.sqrt (1:ℝ) := Real.sqrt_one.symm
      _ < Real.sqrt (1+c) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have ha0:0<a:=by linarith
  have hq:0<q:=inv_pos.mpr ha0
  have hq1:q<1:=by
    dsimp [q]
    rw [←one_div]
    exact (div_lt_one ha0).2 ha
  have hpower:∀i:ℕ,(1+c)^i≤prescribedL (x i):=by
    intro i
    induction i with
    | zero => simpa using orlicz_loglog_ge_one (hx 0).le
    | succ n ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans (hg n)
  have hroot:∀i:ℕ,(Real.sqrt (prescribedL (x i)))⁻¹≤q^i:=by
    intro i
    have hlo: a^i≤Real.sqrt (prescribedL (x i)):=by
      have he:Real.sqrt ((1+c)^i)=a^i:=by
        induction i with
        | zero => simp
        | succ n ih =>
          rw [pow_succ,Real.sqrt_mul (pow_nonneg (by linarith : 0≤1+c) n),ih,pow_succ]
      have h := Real.sqrt_le_sqrt (hpower i)
      rwa [he] at h
    have hp:0<a^i:=pow_pos ha0 i
    have hi:=one_div_le_one_div_of_le hp hlo
    simpa [one_div,q,inv_pow] using hi
  obtain ⟨N,hN⟩:=exists_nat_gt (∑i∈I,(i:ℝ))
  have hIR:I⊆range N:=by
    intro i hi
    have hip:(i:ℝ)≤∑j∈I,(j:ℝ):=
      Finset.single_le_sum (f:=fun j:ℕ=>(j:ℝ)) (fun j _=>by positivity) hi
    exact Finset.mem_range.mpr (by exact_mod_cast (hip.trans_lt hN))
  have hsum:(∑i∈range N,q^i)≤(1-q)⁻¹:=by
    rw [←one_div]
    apply (le_div_iff₀ (by linarith : 0<1-q)).2
    rw [geom_sum_mul_neg]
    have hp:0≤q^N:=pow_nonneg hq.le N
    linarith
  calc
    _≤∑i∈I,q^i:=Finset.sum_le_sum (fun i _=>hroot i)
    _≤∑i∈range N,q^i:=Finset.sum_le_sum_of_subset_of_nonneg hIR
      (fun i _ _=>pow_nonneg hq.le i)
    _≤orliczGeoConstant c:=hsum

#print axioms orlicz_geo_sum
end
end ESS1967
