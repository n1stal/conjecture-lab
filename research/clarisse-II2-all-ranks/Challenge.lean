module
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order

@[expose] public section
open Matrix Finset Complex
open scoped ComplexOrder ComplexConjugate BigOperators
namespace PPTBoundary
noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J]
def dyad (u v : J→ℂ) : Matrix J J ℂ := vecMulVec u (star v)
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
def prodVec (x:A→ℂ) (y:B→ℂ) : A×B→ℂ := fun p=>x p.1*y p.2
def purity {K : Type*} [Fintype K] (X : Matrix K K ℂ) := (X*X).trace.re
end
end PPTBoundary
namespace QubitCollar
noncomputable section
variable {K:Type*} [Fintype K] [DecidableEq K]
def eFrob (X:Matrix K K ℂ):ℝ:=∑i,∑j,‖X i j‖^2
end
end QubitCollar
open PPTBoundary QubitCollar
namespace SchmidtTwo
noncomputable section
variable {A B K:Type*}[Fintype A][Fintype B][Fintype K][DecidableEq A][DecidableEq B][DecidableEq K]
abbrev Mat(A B:Type*):=Matrix (A×B) (A×B) ℂ
def rankK(k:ℕ)(z:A×B→ℂ):Prop:=
  ∃a:Fin k→A→ℂ,∃b:Fin k→B→ℂ,z=∑i,prodVec (a i) (b i)
end
end SchmidtTwo
open SchmidtTwo
namespace SchmidtK
noncomputable section
variable {A B : Type*}[Fintype A][Fintype B][DecidableEq A][DecidableEq B]
def schmidtK (k:ℕ)(X:Mat A B):Prop:=
  ∃ N:ℕ,∃w:Fin N→ℝ,∃z:Fin N→A×B→ℂ,
    (∀i,0≤w i)∧(∀i,rankK k (z i))∧X=∑i,w i •dyad (z i) (z i)
end
end SchmidtK

namespace HildebrandPhysical
noncomputable section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
/-- Transpose only the first physical factor, in the product basis. -/
def pt (X : Matrix (ι × κ) (ι × κ) ℂ) :
    Matrix (ι × κ) (ι × κ) ℂ := fun p q => X (q.1,p.2) (p.1,q.2)
end
end HildebrandPhysical

namespace PPTBoundary
noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J]
def ses (H : Matrix J J ℂ) (x y : J→ℂ) : ℂ := star x ⬝ᵥ (H *ᵥ y)
end
end PPTBoundary

namespace SchmidtTwo
noncomputable section
variable {K A B:Type*}[Fintype K][Fintype A][Fintype B][DecidableEq K][DecidableEq A][DecidableEq B]
def mass (x:K→ℂ):ℝ:=∑i,normSq (x i)
end
end SchmidtTwo

open SchmidtK
namespace SchmidtTwo
noncomputable section
variable {A B:Type*}[Fintype A][Fintype B][DecidableEq A][DecidableEq B]
/-- Positivity on all actual bipartite sums of at most k product vectors. -/
def kBP(k:ℕ)(H:Matrix (A×B) (A×B) ℂ):Prop:=
  ∀z:A×B→ℂ,rankK k z→0≤(ses H z z).re
end
end SchmidtTwo

namespace ClarisseK2
noncomputable section
variable {I:Type*}[Fintype I][DecidableEq I]
def diagVec (a:I→ℝ):I×I→ℂ:=fun p=>if p.1=p.2 then (a p.1:ℂ) else 0
end
end ClarisseK2

open ClarisseK2
namespace ClarisseII2
noncomputable section
def optimalT:ℝ:=(Real.sqrt 4801-15)/88
def optimalL:ℝ:=2*(1-optimalT)/(5*(6+5*optimalT))
def amplitudes:Fin 4→ℝ:=fun i=>if i.val<2 then 2/Real.sqrt 10 else 1/Real.sqrt 10
def filtNumerator(a:Fin 4→ℝ):ℝ:=(∑i,a i*amplitudes i)^2-3*∑i,a i^2*(amplitudes i)^2
def filtDenominator(a:Fin 4→ℝ):ℝ:=3*(∑i,a i)^2-∑i,a i^2
abbrev State:=Mat (Fin 4) (Fin 4)
def noiseRho:State:=dyad (diagVec amplitudes) (diagVec amplitudes)
def counterState:State:=noiseRho+optimalL • (1:State)
/-- Matrix of the conjectured symmetric diagonal filtered reduction
witness: the real diagonal filter is sqrt(a_i) on each local system. -/
def diagonalWitness(a:Fin 4→ℝ):State:=
  diagonal (fun p=>((a p.1*a p.2:ℝ):ℂ)) -
    (1/3:ℝ) • dyad (diagVec a) (diagVec a)
def candidateRatios:Set ℝ:=
    {r|∃a:Fin 4→ℝ,(∀i,0≤a i)∧(∑i,a i^2)=1∧
       r=filtNumerator a/filtDenominator a}
def conjecturedBound:ℝ:=sSup candidateRatios
/-- Actual unnormalized random Schmidt robustness (the noise matrix
is the identity, not a fixed-dimension proxy). -/
def feasibleNoise(k:ℕ)(rho:State):Set ℝ:={e|0≤e∧schmidtK k (rho+e • (1:State))}
def randomRobust(k:ℕ)(rho:State):ℝ:=sInf (feasibleNoise k rho)
end
end ClarisseII2

namespace ClarisseII2All
noncomputable section
abbrev State(J:Type*):=Mat J J
variable {J:Type*}[Fintype J][DecidableEq J]
def numerator(k:ℕ)(b a:J→ℝ):ℝ:=(∑i,a i*b i)^2-(k:ℝ)*∑i,(a i)^2*(b i)^2
def denominator(k:ℕ)(a:J→ℝ):ℝ:=(k:ℝ)*(∑i,a i)^2-∑i,(a i)^2
def rho(b:J→ℝ):State J:=dyad (diagVec b) (diagVec b)
def noise(b:J→ℝ)(lam:ℝ):State J:=rho b+lam • (1:State J)
/-- Exact normalized source witness ratio family, with no restriction
on positive diagonal filter shape beyond Clarisse's normalization. -/
def candidateRatios(k:ℕ)(b:J→ℝ):Set ℝ:=
  {r|∃a:J→ℝ,(∀i,0≤a i)∧(∑i,a i^2)=1∧r=numerator k b a/denominator k a}
def conjecturedBound(k:ℕ)(b:J→ℝ):ℝ:=sSup (candidateRatios k b)
def feasibleNoise(k:ℕ)(b:J→ℝ):Set ℝ:={e|0≤e∧schmidtK k (noise b e)}
def randomRobust(k:ℕ)(b:J→ℝ):ℝ:=sInf (feasibleNoise k b)
abbrev GroupIndex(u v:ℕ):=Fin u⊕Fin v
def groupAmplitudes(u v:ℕ)(x y:ℝ):GroupIndex u v→ℝ:=Sum.elim (fun _=>x) (fun _=>y)
/-- Explicit counterexample in every Schmidt rank k≥3,
on (k+1)-by-(k+1) physical systems. The first group has two
amplitudes 2/sqrt(k+7), every other amplitude 1/sqrt(k+7). -/
def explicitAmplitudes(k:ℕ):GroupIndex 2 (k-1)→ℝ:=
  groupAmplitudes 2 (k-1) (2/Real.sqrt ((k:ℝ)+7)) (1/Real.sqrt ((k:ℝ)+7))
end
end ClarisseII2All

namespace ClarisseII2
noncomputable section
theorem clarisse_conjecture_II2_false:
    conjecturedBound<randomRobust 3 noiseRho∧
    randomRobust 3 noiseRho<16*conjecturedBound:=by sorry

theorem clarisse_II2_witness_counterexample:
    noiseRho.PosSemidef∧noiseRho.trace=1∧0<optimalL∧
    (∀a:Fin 4→ℝ,(∀i,0≤a i)→
      kBP 3 (diagonalWitness a)∧
      (diagonalWitness a*counterState).trace.re≥0)∧
    ¬schmidtK 3 counterState∧
    ∃W:State,W.IsHermitian∧kBP 3 W∧(W*counterState).trace.re<0:=by sorry

theorem exact_conjectured_bound:conjecturedBound=optimalL:=by sorry
end
end ClarisseII2

namespace ClarisseII2All
noncomputable section
theorem two_amplitude_counterexample(k u v:ℕ)(hu:2≤u)(hv:2≤v)(hd:u+v=k+1)
    (x y:ℝ)(hx:0<x)(hy:0<y)(hne:x≠y)
    (hn:(u:ℝ)*x^2+(v:ℝ)*y^2=1)
    (hspread:max (x^2) (y^2)<(k:ℝ)*((k:ℝ)-1)*min (x^2) (y^2)):
    conjecturedBound k (groupAmplitudes u v x y)<
      randomRobust k (groupAmplitudes u v x y):=by sorry

theorem clarisse_II2_normalized_counterexample_all_k(k:ℕ)(hk:3≤k):
    (∀i,0<explicitAmplitudes k i)∧
    (∑i,(explicitAmplitudes k i)^2)=1∧
    (rho (explicitAmplitudes k)).PosSemidef∧
    (rho (explicitAmplitudes k)).trace=1∧
    0<conjecturedBound k (explicitAmplitudes k)∧
    conjecturedBound k (explicitAmplitudes k)<randomRobust k (explicitAmplitudes k):=by sorry

theorem two_pair_rank_two_counterexample(x y:ℝ)(hx:0<x)(hy:0<y)
    (hlo:7*y<2*x)(hhi:x<7*y)(hn:2*(x^2+y^2)=1):
    let b:Fin 4→ℝ:=fun i=>if i.val<2 then x else y
    conjecturedBound 2 b=2*x*y/7 ∧ 2*x*y/7<randomRobust 2 b:=by sorry

theorem clarisse_II2_rank_two_counterexample:
    let b:Fin 4→ℝ:=fun i=>if i.val<2 then 4/Real.sqrt 34 else 1/Real.sqrt 34
    (∀i,0<b i)∧(∑i,b i^2)=1∧
    (rho b).PosSemidef∧(rho b).trace=1∧
    conjecturedBound 2 b=4/119∧4/119<randomRobust 2 b:=by sorry
end
end ClarisseII2All
