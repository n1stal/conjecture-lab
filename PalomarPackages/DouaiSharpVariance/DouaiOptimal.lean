module
public import SimplexVariance
public import InterceptReindex
public import SylvesterPairs

@[expose] public section

open Finset Filter Set DouaiStellar DouaiStar DouaiBarycentric
open scoped Topology
namespace DouaiSharp

/-- The actual, full-dimensional, reflexive shifted-axis simplices with
intercepts s_0,...,s_k,2K.  The ordinary h*-numerator is determined by
all lattice counts. The only non-unit lattice edge in the dual is of
lattice length two and contributes in both orientations. -/
theorem sylvesterPoly_excess (k:ℕ):
    varianceExcess (sylvesterPoly k)=
      (1-(∑i∈range (k+1),(term i)^2)+1/(den (k+1):ℝ)^2)/12:=by
  let S:=sylvesterData k
  have law:SimplexSupportLaw (reindexed (sylvesterPoly k)).normals S.prob:=by
    rw [sylvesterPoly_reindexed_normals k]
    refine ⟨S.prob_sum,fun h=>⟨S.supportShift h,fun u hu=>?_⟩⟩
    exact S.support_decompose h u hu
  rw [simplex_excess _ (sylvesterPoly_strict k) S.prob law,sylvesterPoly_reindexed_normals k]
  have pre:=sylvester_weighted_pairs k
  change _=(1-pref (fun i=>(term i)^2) (k+1)+1/(den (k+1):ℝ)^2)/12
  dsimp only [S]
  rw [pre];simp [one_div]
theorem sylvesterPoly_limit:Tendsto (fun k=>varianceExcess (sylvesterPoly k)) atTop (𝓝 sharpConstant):=by
  simp_rw [sylvesterPoly_excess]
  exact model_limit.comp ((strictMono_nat_of_lt_succ (f:=fun k:ℕ=>k+1) (fun k=>by omega)).tendsto_atTop)

/-- All excess values in positive dimensions, using a standard finite
coordinate space to avoid any universe-dependent collection. -/
def excessValues:Set ℝ:={r|∃n:ℕ,∃P:ReflexiveHV (Fin (n+1)),r=varianceExcess P}

theorem sylvesterPoly_mem (k:ℕ):varianceExcess (sylvesterPoly k)∈excessValues:=by
  let e:Dim k≃Fin ((k+1)+1):=(dimEquiv k).symm
  exact ⟨k+1,transportPoly e (sylvesterPoly k),(transport_excess e _).symm⟩
theorem sharpConstant_lt_mem {r:ℝ}(hr:r∈excessValues):sharpConstant<r:=by
  obtain ⟨n,P,rfl⟩:=hr
  exact varianceExcess_gt_sylvester P (by simp)

theorem isGLB_varianceExcess:IsGLB excessValues sharpConstant:=by
  refine ⟨fun r hr=>(sharpConstant_lt_mem hr).le,fun c hc=>?_⟩
  apply le_of_tendsto_of_tendsto' (g:=fun k=>varianceExcess (sylvesterPoly k)) tendsto_const_nhds sylvesterPoly_limit
  intro k;exact hc (sylvesterPoly_mem k)

/-- Exact infimum and nonattainment: the optimal dimension-independent
constant answering Douai's Remark 3.13, not the two fixed-rank claims of
Conjecture 3.12. -/
theorem sharp_uniform_variance : sInf excessValues=sharpConstant ∧ sharpConstant∉excessValues:=by
  refine ⟨isGLB_varianceExcess.csInf_eq ⟨_,sylvesterPoly_mem 0⟩,fun h=>?_⟩
  exact (lt_irrefl _) (sharpConstant_lt_mem h)
end DouaiSharp
#print axioms DouaiSharp.sharp_uniform_variance
#print axioms DouaiSharp.sylvesterPoly_excess
