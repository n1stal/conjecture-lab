module
public import DKPerfect
public import Mathlib.RingTheory.PowerSeries.WellKnown
@[expose] public section
namespace DK
open Finset BigOperators
open PowerSeries
noncomputable def ehrhartSeries (N:ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun t=>(latticeCount N t:ℤ)
noncomputable def hStar (N:ℕ) : PowerSeries ℤ :=
  ehrhartSeries N*(1-X)^(N+1)
noncomputable def pSeries (N:ℕ) : PowerSeries ℤ :=
  ∑ S:PerfectSets N,X^(S.1.card/2)
noncomputable def binomSeries (N:ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun t=>((N+t).choose N:ℤ)
lemma binom_shift (N m t:ℕ) (hn:0<N) :
    coeff t (X^m*binomSeries N)=((t+N-m).choose N:ℤ) := by
  rw [coeff_X_pow_mul']
  by_cases hm:m≤t
  · rw [ite_eq_left hm]
    simp only [binomSeries,coeff_mk]
    congr 2
    omega
  · rw [ite_eq_right hm]
    have he:(t+N-m).choose N=0:=Nat.choose_eq_zero_of_lt (by omega)
    simp [he]
theorem ehrhartSeries_odd {n:ℕ} (hn:Even n) :
    ehrhartSeries (n+1)=(pSeries (n+1)+X^(n/2+1))*binomSeries (n+1) := by
  ext t
  simp only [ehrhartSeries,coeff_mk,add_mul,map_add,pSeries,sum_mul,map_sum,binom_shift _ _ _ (Nat.succ_pos _)]
  rw [odd_ehrhart_formula hn]
  unfold perfectCountFormula
  push_cast
  rfl
theorem davis_kohl_odd {n:ℕ} (hn:Even n) :
    hStar (n+1)=pSeries (n+1)+X^(n/2+1) := by
  unfold hStar
  rw [ehrhartSeries_odd hn,mul_assoc]
  have he:binomSeries (n+1)*(1-X)^((n+1)+1)=1:=
    PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one ℤ (n+1)
  rw [he,mul_one]
#print axioms davis_kohl_odd
end DK
