module
public import CompactInterval
@[expose] public section
open Set Finset MeasureTheory EhrhartCluster
open scoped Pointwise
namespace BraunQuestion
variable {I R:Type*} [Fintype I] [Fintype R]
theorem one_fibre_count_error (b:I→R→ℤ)(C:I→Set (Unit→ℝ))(cp:∀i,IsCompact (C i))
    (cv:∀i,Convex ℝ (C i))(ne:∀i,(C i).Nonempty)(m:ℕ):
    |(integerCount (mixedHull (fun i=>zcast (b i)) C) m:ℝ)-mixedSum b C m|≤(baseIndices b m).card := by
  classical
  let S:=(m:ℝ) • mixedHull (fun i=>zcast (b i)) C
  let T:=baseIndices b m
  let F:=fun a:R→ℤ=>{x:Unit→ℝ|(zcast a,x)∈S}
  have hF(a:R→ℤ):IsCompact (F a) := dilated_fibre_compact _ _ cp cv ne m _
  have vF(a:R→ℤ):Convex ℝ (F a) := dilated_fibre_convex _ _ m _
  have G:∀z:Unit→ℤ,gridLift 1 z=zcast z := by intro z;funext u;simp [gridLift,zcast]
  have hd:=count_decompose T S 1 (by decide)
    (fun a z hz=>in_base b m C (a,gridLift 1 z) hz)
    (fun a _=>hF a)
  simp only [G] at hd
  change |(Nat.card {p:(R→ℤ)×(Unit→ℤ)//(zcast p.1,zcast p.2)∈S}:ℝ)-
       ∑a∈T,volume.real (F a)|≤T.card
  rw [hd,Nat.cast_sum,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑a∈T, |(Nat.card {z:Unit→ℤ//zcast z∈F a}:ℝ)-volume.real (F a)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑_a∈T,(1:ℝ) := Finset.sum_le_sum fun a _=>compact_unit_discrepancy (F a) (hF a) (vF a)
    _ = T.card := by simp
#print axioms one_fibre_count_error
end BraunQuestion
