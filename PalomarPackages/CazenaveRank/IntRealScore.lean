module

public import SmallGraphScore
public import RealBase

@[expose] public section

namespace CazenaveRank
set_option linter.unusedSectionVars false
open PolyCert Finset SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem int_normalized_bound (hpos : ∀ v : V,0<G.degree v)
    (hdeg : ∀ v,G.degree v≤54) :
    ((∑ v,intWeight G v * ∑ x∈G.neighborFinset v,intWeight G x : ℕ):ℝ)/(K:ℝ)^2 ≤
      2*randic G := by
  have hw : ∀ v, (intWeight G v:ℝ)/(K:ℝ) ≤ 1/root G v := by
    intro v
    exact inv_sqrt_lb (G.degree v) (hpos v) (hdeg v)
  have hw' : ∀ v x, ((intWeight G v:ℝ)/(K:ℝ))*((intWeight G x:ℝ)/(K:ℝ)) ≤ weight G v x := by
    intro v x
    have h := mul_le_mul (hw v) (hw x) (by positivity) (by unfold root; positivity)
    unfold weight
    convert h using 1; ring
  have hsum := sum_le_sum (s:=(univ : Finset V))
    (fun v _ => sum_le_sum (s:=G.neighborFinset v) (fun x _=> hw' v x))
  unfold randic row
  have hk : (K:ℝ)≠0 := by norm_num [K]
  push_cast
  simp_rw [div_eq_mul_inv, mul_assoc] at hsum
  have he : ((∑ v,(intWeight G v:ℝ) * ∑ x∈G.neighborFinset v,(intWeight G x:ℝ)))/(K:ℝ)^2 =
    ∑ v, ∑ x∈G.neighborFinset v,
      ((intWeight G v:ℝ)/(K:ℝ))*((intWeight G x:ℝ)/(K:ℝ)) := by
    simp_rw [div_eq_mul_inv, Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro x _
    field_simp [hk]
  rw [he]
  -- cancellation of the two factors surrounding the row sum
  linarith only [sum_le_sum (s:=(univ : Finset V)) (fun v _ => sum_le_sum (s:=G.neighborFinset v) (fun x _=> hw' v x))]

end CazenaveRank
