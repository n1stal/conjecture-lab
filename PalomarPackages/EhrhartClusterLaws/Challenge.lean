module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Order.Floor.Ring
@[expose] public section
open Set Filter Topology MeasureTheory Finset
open scoped Pointwise
namespace BraunQuestion
def castZ {I:Type*}(z:I→ℤ):I→ℝ:=fun i=>(z i:ℝ)
def hull {d:ℕ}(S:Finset (Fin d→ℤ)):Set (Fin d→ℝ):=convexHull ℝ (castZ '' (S:Set (Fin d→ℤ)))
noncomputable def coeff (d j:ℕ)(L:ℕ→ℝ):ℝ:=
  ∑m∈range (j+1),(-1:ℝ)^(j-m)*(Nat.choose (d+1) (j-m):ℝ)*L m
/-- Actual normalized coefficient of the Ehrhart numerator, by coefficient
extraction from (1-t)^(d+1) times the integer point counting series. -/
noncomputable def prob {d:ℕ}(S:Finset (Fin d→ℤ))(j:Fin (d+1)):ℝ:=
  coeff d j (fun m=>(Nat.card {z:Fin d→ℤ//castZ z∈(m:ℝ) • hull S}:ℝ))/
     ((d.factorial:ℝ)*volume.real (hull S))
def laws(d:ℕ):Set (Fin (d+1)→ℝ):={p|∃S:Finset (Fin d→ℤ),0<volume.real (hull S) ∧ prob S=p}
/-- The mixed body is a single convex hull, not the limit of some unknown sequence. -/
def body {r:ℕ}{J:Type}(Y:Finset (Fin r→ℤ))(C:↥Y→Set (J→ℝ)):Set ((Fin r→ℝ)×(J→ℝ)):=
  convexHull ℝ (⋃i:↥Y,({castZ i.val}:Set (Fin r→ℝ))×ˢ(C i))
/-- Only finitely many slices in this sum have nonzero volume. -/
noncomputable def slices {r:ℕ}{J:Type}[_finJ:Fintype J](Y:Finset (Fin r→ℤ))(C:↥Y→Set (J→ℝ))(m:ℕ):ℝ:=
  ∑' a:Fin r→ℤ,volume.real {v:J→ℝ|(castZ a,v)∈(m:ℝ) • body Y C}
noncomputable def mixed {d r:ℕ}{J:Type}[_finJ:Fintype J](Y:Finset (Fin r→ℤ))(C:↥Y→Set (J→ℝ))(j:Fin (d+1)):ℝ:=
  coeff d j (slices Y C)/((d.factorial:ℝ)*volume.real (body Y C))
/-- All data for one limiting law; J is a finite coordinate index set, not
an ambient lattice or sequence of polytopes. -/
structure Model(d:ℕ) where
  r:ℕ
  J:Type
  cardJ:Fintype J
  posJ:Nonempty J
  dim:d=r+@Fintype.card J cardJ
  Y:Finset (Fin r→ℤ)
  C:↥Y→Set (J→ℝ)
  compact:∀i,IsCompact (C i)
  convex:∀i,Convex ℝ (C i)
  nonempty:∀i,(C i).Nonempty
  pos: let _finJ:=cardJ; 0<volume.real (body Y C)
noncomputable def Model.vector {d:ℕ}(m:Model d):Fin (d+1)→ℝ:=let _finJ:=m.cardJ; mixed m.Y m.C
/-- Direct construction: take the integer floors of q times every fibre,
then the convex hull of those lattice points over their original layers. -/
noncomputable def rounded {r:ℕ}{J:Type}(Y:Finset (Fin r→ℤ))(C:↥Y→Set (J→ℝ))(q:ℕ):Set ((Fin r→ℝ)×(J→ℝ)):=
  convexHull ℝ (⋃i:↥Y,({castZ i.val}:Set (Fin r→ℝ))×ˢ
    ((fun x:J→ℝ=>fun j=>(⌊(q:ℝ)*x j⌋:ℝ)) '' C i))
noncomputable def pairProb {d r:ℕ}{J:Type}[_finJ:Fintype J](P:Set ((Fin r→ℝ)×(J→ℝ)))(j:Fin (d+1)):ℝ:=
  coeff d j (fun m=>(Nat.card {z:(Fin r→ℤ)×(J→ℤ)//(castZ z.1,castZ z.2)∈(m:ℝ) • P}:ℝ))/
    ((d.factorial:ℝ)*volume.real P)
def Model.realizes {d:ℕ}(m:Model d):Prop:=
  let _finJ:=m.cardJ
  let Q:=fun n:ℕ=>rounded m.Y m.C (n+1)
  (∀n,∃V:Finset ((Fin m.r→ℤ)×(m.J→ℤ)),Q n=convexHull ℝ ((fun z:(Fin m.r→ℤ)×(m.J→ℤ)=> (castZ z.1,castZ z.2)) '' (V:Set ((Fin m.r→ℤ)×(m.J→ℤ))))) ∧
  Tendsto (fun n=>volume.real (Q n)) atTop atTop ∧
  Tendsto (fun n=>pairProb (d:=d) (Q n)) atTop (𝓝 m.vector)
end BraunQuestion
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
namespace BraunQuestion
theorem braun_question_5_3 (d:ℕ)(_hd:2≤d):
    (∀p:Fin (d+1)→ℝ, AccPt p (𝓟 (laws d)) ↔ ∃m:Model d,p=m.vector) ∧
    ∀m:Model d,m.realizes := by
  sorry

/-- Finite-data closure characterization: all cluster laws are precisely
the closure of the single-continuous-coordinate integer vertex laws. -/
theorem braun_question_5_3_interval_closure (d:ℕ)(_hd:2≤d):
    {p:Fin (d+1)→ℝ | AccPt p (𝓟 (laws d))} = closure (finiteIntervalLaws d) := by
  sorry
end BraunQuestion
