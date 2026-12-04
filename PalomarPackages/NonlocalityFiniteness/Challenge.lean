module
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
@[expose] public section
noncomputable section
open scoped BigOperators Matrix MeasureTheory
open MeasureTheory

namespace NonlocalDichotomy.Statement

/-- Literal finite nonsignalling probability table with actual marginal laws. -/
structure Box (X Y U V:Type) [Fintype U] [Fintype V] where
  prob : X→Y→U→V→ℝ
  left : X→U→ℝ
  right : Y→V→ℝ
  nonneg : ∀ x y a b,0≤prob x y a b
  left_mass : ∀ x y a,(∑ b,prob x y a b)=left x a
  right_mass : ∀ x y b,(∑ a,prob x y a b)=right y b
  left_norm : ∀ x,∑ a,left x a=1
  right_norm : ∀ y,∑ b,right y b=1

/-- Any finite local adaptive marginal query tree. Each query is to
a fresh independent copy of the named resource type. -/
inductive QueryTree (L X U O:Type) where
  | leaf (o:O)
  | query (resource:L)(input:X)(children:U→QueryTree L X U O)

def QueryTree.eval {L X U O:Type} [Fintype U] [DecidableEq O]
    (m:L→X→U→ℝ) : QueryTree L X U O→O→ℝ
  | .leaf out,o => if out=o then 1 else 0
  | .query r x children,o => ∑ u,m r x u*(children u).eval m o

/-- Conservative enlarged class of all ordinary effective NS
behaviours whose Alice marginal is the actual terminal law of such
a finite tree. It contains all finite independent-resource wirings
with arbitrary distinct local query orders. -/
def Compatible {L X Y U V G O:Type} [Fintype U] [Fintype V]
    [Fintype O] [DecidableEq O] (S:L→Box X Y U V)(P:Box G G O O) : Prop :=
  ∃ t:G→QueryTree L X U O,∀ g o,P.left g o=(t g).eval (fun r=>(S r).left) o

abbrev Coord (n:ℕ) := Bool×Fin n
abbrev Context (n:ℕ) := Fin (n+1)×Fin (n+1)
abbrev Projectors (n:ℕ) := Context n→Coord n→Matrix (Coord n) (Coord n) ℂ

/-- Unnormalized actual maximally-entangled ket Σ_i |ii>. -/
def ket {n:ℕ}(i j:Coord n):ℂ := if i=j then 1 else 0

/-- Literal complex Born value on the normalized maximally-entangled
state and the displayed local PVMs. -/
def Born {n:ℕ}(E:Projectors n)(g h:Context n)(a b:Coord n):ℝ :=
  (∑ i:Coord n,∑ j:Coord n,∑ k:Coord n,∑ l:Coord n,
    star (ket i j)*E g a i k*E h b j l*ket k l).re/
      (Fintype.card (Coord n):ℝ)

/-- The same finite actual experiment excludes every finite
deterministic wiring and arbitrary ordinary-randomness mixtures.
The latter may have arbitrarily large finite preselected budgets;
each fixed ordinary seed must still select a finite tree. -/
def PhysicalObstruction {L X Y U V:Type} [Fintype U] [Fintype V]
    (S:L→Box X Y U V)(n:ℕ)(E:Projectors n) : Prop :=
  (∀ g a,E g a*E g a=E g a) ∧
  (∀ g a,(E g a)ᴴ=E g a) ∧
  (∀ g,∑ a:Coord n,E g a=1) ∧
  (∀ g a,∑ i:Coord n,E g a i i=1) ∧
  ((∑ i:Coord n,∑ j:Coord n,Complex.normSq (ket i j))=(2*n:ℕ)) ∧
  (∀ g h a b,0≤Born E g h a b) ∧
  (∀ g h,∑ a:Coord n,∑ b:Coord n,Born E g h a b=1) ∧
  (∀ (P:Box (Context n) (Context n) (Coord n) (Coord n)),
    Compatible S P→
      ¬(∀ g h a b,Born E g h a b=0→P.prob g h a b=0)) ∧
  (∀ (Ω:Type) [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (P:Ω→Box (Context n) (Context n) (Coord n) (Coord n)),
    (∀ᵐ ω ∂μ,Compatible S (P ω))→
    (∀ g h a b,Integrable (fun ω=>(P ω).prob g h a b) μ)→
    ¬(∀ g h a b,Born E g h a b=0→(∫ ω,(P ω).prob g h a b ∂μ)=0))

/-- Actual ordinary binary PR probability law. -/
def prLaw (x y a b:Bool):ℝ := if (a != b)=(x && y) then 1/2 else 0

abbrev Bits (k:ℕ) := Fin k→ZMod 2
abbrev Transcript (X Y:Type)(k:ℕ) := (X→Bits k)×(Y→Bits k)

/-- Proof-free encoding, decoding and arbitrary finite permutation
data; the theorem proves the left-inverse condition. -/
structure Circuit (X Y A:Type)(k:ℕ) where
  encode : A→Bits k
  decode : Bits k→A
  perm : X→Y→(A≃A)

section Circuit
variable {X Y A:Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {k:ℕ} (Q:Circuit X Y A k)

def aggregate {I:Type} [Fintype I] (u:I→Bits k):Bits k := ∑ i,u i

def aliceOut (α:Transcript X Y k):A := Q.decode (aggregate α.1)
def bobOut (β:Transcript X Y k):A := Q.decode (aggregate β.2)

def aliceAccept (α:Transcript X Y k):Prop :=
  Q.encode (aliceOut Q α)=aggregate α.1 ∧ aggregate α.2=0

def bobAccept (β:Transcript X Y k):Prop :=
  Q.encode (bobOut Q β)=aggregate β.2 ∧ aggregate β.1=0

/-- One actual binary PR pair, with exact mass 1/2 on its parity support. -/
def prBit (x y a b:ZMod 2):ℝ := if b=a+x*y then 1/2 else 0

/-- Product of the actual labelled PR laws, with Alice's U batch
queried first and Bob's V batch queried first. Each second-batch
input uses only its own earlier local transcript. -/
def rawProb (x:X)(y:Y)(α β:Transcript X Y k):ℝ :=
  (∏ x':X,∏ j:Fin k,
    prBit (if x'=x then 1 else 0)
      (Q.encode ((Q.perm x' y).symm (bobOut Q β)) j)
      (α.1 x' j) (β.1 x' j))*
  (∏ y':Y,∏ j:Fin k,
    prBit (Q.encode (Q.perm x y' (aliceOut Q α)) j)
      (if y'=y then 1 else 0) (α.2 y' j) (β.2 y' j))

variable [Fintype A] [DecidableEq A]

def successMass (x:X)(y:Y)(a b:A):ℝ := by
  classical
  exact ∑ α:Transcript X Y k,∑ β:Transcript X Y k,
    if aliceAccept Q α ∧ aliceOut Q α=a ∧ bobOut Q β=b
    then rawProb Q x y α β else 0

def stoppingProbability (A:Type) [Fintype A] (k:ℕ):ℝ :=
  (Fintype.card A:ℝ)/(2:ℝ)^(2*k)

/-- Countably repeated fresh trials, unconditional final mass;
the theorem establishes probability-one termination and finite mean. -/
def finalLaw (x:X)(y:Y)(a b:A):ℝ :=
  ∑' r:ℕ,(1-stoppingProbability A k)^r*successMass Q x y a b

def meanCalls (X Y A:Type) [Fintype X] [Fintype Y] [Fintype A]
    (k:ℕ):ℝ :=
  ((k*(Fintype.card X+Fintype.card Y):ℕ):ℝ)*
    (∑' r:ℕ,(1-stoppingProbability A k)^r)

def coarseLaw {U V:Type} [DecidableEq U] [DecidableEq V]
    (ra:X→A→U)(rb:Y→A→V)(x:X)(y:Y)(a:U)(b:V):ℝ :=
  ∑ i:A,∑ j:A,if ra x i=a ∧ rb y j=b then finalLaw Q x y i j else 0

def permutationLaw (x:X)(y:Y)(a b:A):ℝ :=
  if b=Q.perm x y a then 1/(Fintype.card A:ℝ) else 0

def fallbackLaw (a0 b0 a b:A):ℝ := if a=a0 ∧ b=b0 then 1 else 0

def finiteLaw (x:X)(y:Y)(a0 b0:A)(R:ℕ)(a b:A):ℝ :=
  (∑ r ∈ Finset.range R,(1-stoppingProbability A k)^r*successMass Q x y a b)+
    (1-stoppingProbability A k)^R*fallbackLaw a0 b0 a b

end Circuit

end NonlocalDichotomy.Statement
namespace NonlocalDichotomy
open Statement

/-- Fixed finite actual quantum experiment excludes every finite
preselected budget of the supplied finite NS resource family. -/
theorem fixed_finite_quantum_obstruction {L X Y U V:Type}
    [Finite L] [Finite X] [Finite Y] [Fintype U] [Fintype V]
    (S:L→Box X Y U V) :
    ∃ p:ℕ,p.Prime ∧ ∃ E:Projectors p,PhysicalObstruction S p E := by sorry

/-- Explicit dimension-six, sixteen-setting quantum obstruction to
arbitrarily many but finitely preselected ordinary binary PR boxes. -/
theorem fixed_binary_PR_obstruction (S:Unit→Box Bool Bool Bool Bool)
    (hp:∀ x y a b,(S ()).prob x y a b=prLaw x y a b) :
    ∃ E:Projectors 3,PhysicalObstruction S 3 E := by sorry

/-- Full arbitrary-real finite nonsignalling exact finite-expected
universality, with an actual crossed ordinary binary PR circuit in
each shared-randomness component and literal unconditional final law. -/
theorem exact_all_NS_finite_expected {X Y U V:Type}
    [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    [DecidableEq X] [DecidableEq Y] [DecidableEq U] [DecidableEq V]
    [Nonempty X] [Nonempty Y] (P:Box X Y U V) :
    ∃ N:ℕ,∃ w:Fin N→ℝ,∃ d k:Fin N→ℕ,
      ∃ Q:(j:Fin N)→Circuit X Y (Fin (d j)) (k j),
      ∃ ra:(j:Fin N)→X→Fin (d j)→U,
      ∃ rb:(j:Fin N)→Y→Fin (d j)→V,
        (∀ j,0≤w j) ∧ (∑ j,w j=1) ∧
        (∀ j,0<d j ∧ d j≤2^(k j) ∧ 2^(k j)<2*d j ∧
          ∀ a,(Q j).decode ((Q j).encode a)=a) ∧
        (∀ j x y α β,0<rawProb (Q j) x y α β→
          (aliceAccept (Q j) α ↔ bobAccept (Q j) β)) ∧
        (∀ j x y,∑ α:Transcript X Y (k j),∑ β:Transcript X Y (k j),
          rawProb (Q j) x y α β=1) ∧
        (∀ j x y,∑ a:Fin (d j),∑ b:Fin (d j),
          successMass (Q j) x y a b=stoppingProbability (Fin (d j)) (k j)) ∧
        (∀ j,(∑' r:ℕ,(1-stoppingProbability (Fin (d j)) (k j))^r*
          stoppingProbability (Fin (d j)) (k j))=1) ∧
        (∀ j,meanCalls X Y (Fin (d j)) (k j)≤
          4*(d j:ℝ)*((k j*(Fintype.card X+Fintype.card Y):ℕ):ℝ)) ∧
        (∀ x y a b,P.prob x y a b=
          ∑ j,w j*coarseLaw (Q j) (ra j) (rb j) x y a b) := by sorry

/-- Uniform permutation targets, including the rational lift of
Forster--Wolf, with a polynomial-in-d expected bound and exact
finite truncation total-variation estimate. -/
theorem permutation_quantitative {X Y A:Type}
    [Fintype X] [Fintype Y] [Fintype A] [DecidableEq X] [DecidableEq Y]
    [DecidableEq A] [Nonempty X] [Nonempty Y] [Nonempty A]
    (π:X→Y→(A≃A)) :
    ∃ k:ℕ,∃ Q:Circuit X Y A k,Q.perm=π ∧
      (∀ a,Q.decode (Q.encode a)=a) ∧
      Fintype.card A≤2^k ∧ 2^k<2*Fintype.card A ∧
      (∀ x y α β,0<rawProb Q x y α β→
        (aliceAccept Q α ↔ bobAccept Q β)) ∧
      (∀ x y,∑ α:Transcript X Y k,∑ β:Transcript X Y k,rawProb Q x y α β=1) ∧
      (∀ x y,∑ a:A,∑ b:A,successMass Q x y a b=stoppingProbability A k) ∧
      (∀ x y a b,finalLaw Q x y a b=permutationLaw Q x y a b) ∧
      meanCalls X Y A k≤4*(Fintype.card A:ℝ)*
        ((k*(Fintype.card X+Fintype.card Y):ℕ):ℝ) ∧
      (∀ x y a0 b0 R,
        (1/2:ℝ)*(∑ a:A,∑ b:A,|finiteLaw Q x y a0 b0 R a b-
          permutationLaw Q x y a b|)≤
          Real.exp (-(stoppingProbability A k)*(R:ℝ))) := by sorry
end NonlocalDichotomy
