module
public import DouaiOptimal
@[expose] public section
namespace DouaiSharp
open Set Finset Filter DouaiStellar DouaiStar DouaiBarycentric
open scoped Topology
def dimensionalValues (k:ℕ):Set ℝ:={r|∃P:ReflexiveHV (Dim k),r=varianceExcess P}
theorem sylvester_mem_dimensional (k:ℕ):varianceExcess (sylvesterPoly k)∈dimensionalValues k:=⟨_,rfl⟩
theorem dim_lower(k:ℕ):sharpConstant≤sInf (dimensionalValues k):=by
  apply le_csInf ⟨_,sylvester_mem_dimensional k⟩
  rintro r ⟨P,rfl⟩;exact (excess_dim_succ P).le
theorem dim_upper(k:ℕ):sInf (dimensionalValues k)≤varianceExcess (sylvesterPoly k):=by
  apply csInf_le _ (sylvester_mem_dimensional k)
  exact ⟨sharpConstant,fun r ⟨P,hP⟩=>hP ▸ (excess_dim_succ P).le⟩
/-- Fixed-dimensional infima converge to the Sylvester constant as dimension
increases. No monotonicity of these infima or location of their minimizer is assumed. -/
theorem dimension_infimum_limit:Tendsto (fun k=>sInf (dimensionalValues k)) atTop (𝓝 sharpConstant):=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds sylvesterPoly_limit dim_lower dim_upper
/-- A simple rational certificate that the sharp limit is positive. -/
theorem sharpConstant_ge_one_twentyfourth : (1:ℝ)/24 ≤ sharpConstant := by
  have H (k:ℕ) : (∑ i∈range k,(term i)^2)≤(1:ℝ)/2 := by
    calc _ ≤ (1/2:ℝ)*pref term k := by
              unfold pref
              rw [mul_sum]
              apply sum_le_sum
              intro i hi
              have hd:(1:ℝ)≤(den i:ℝ):=by exact_mod_cast den_pos i
              have ht:term i≤1/2:=by
                unfold term;apply (div_le_iff₀ (by positivity)).mpr;linarith
              nlinarith [mul_nonneg (term_pos i).le (sub_nonneg.mpr ht)]
         _ ≤ 1/2 := by rw [term_pref]; linarith [show (0:ℝ)≤1/(den k:ℝ) by positivity]
  have hs:squareSeries≤(1:ℝ)/2 := le_of_tendsto_of_tendsto' term_sq_summable.tendsto_sum_tsum_nat tendsto_const_nhds H
  unfold sharpConstant;linarith
end DouaiSharp
#print axioms DouaiSharp.dimension_infimum_limit
