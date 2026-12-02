module
public import BraunDefinitions
@[expose] public section
open Set Filter Topology MeasureTheory Finset
open scoped Pointwise
namespace BraunQuestion
/-- Finite integer vertex data, with a single continuous coordinate. -/
def finiteIntervalBody {r:ℕ}(V:Finset ((Fin r→ℤ)×(Unit→ℤ))):Set ((Fin r→ℝ)×(Unit→ℝ)):=
  convexHull ℝ ((fun z:(Fin r→ℤ)×(Unit→ℤ)=>(castZ z.1,castZ z.2)) '' (V:Set ((Fin r→ℤ)×(Unit→ℤ))))
/-- Sum of ordinary lengths across the finitely many integral transverse slices. -/
noncomputable def finiteIntervalSlices {r:ℕ}(V:Finset ((Fin r→ℤ)×(Unit→ℤ)))(m:ℕ):ℝ:=
  ∑' a:Fin r→ℤ, volume.real {y:Unit→ℝ | (castZ a,y)∈(m:ℝ) • finiteIntervalBody V}
noncomputable def finiteIntervalVector {d r:ℕ}(V:Finset ((Fin r→ℤ)×(Unit→ℤ)))(j:Fin (d+1)):ℝ:=
  coeff d j (finiteIntervalSlices V)/((d.factorial:ℝ)*volume.real (finiteIntervalBody V))
/-- A countably parametrized set of finite-data laws, not a set defined via
unknown sequences of lattice polytopes. -/
def finiteIntervalLaws (d:ℕ):Set (Fin (d+1)→ℝ):=
  {p | ∃ r:ℕ,r+1=d ∧ ∃V:Finset ((Fin r→ℤ)×(Unit→ℤ)),
    0<volume.real (finiteIntervalBody V) ∧ p=finiteIntervalVector V}
end BraunQuestion
