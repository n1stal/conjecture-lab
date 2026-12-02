module
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.NormNum
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.Pi
@[expose] public section
namespace QMatroidConnectivity
noncomputable section
open Module
variable {F V:Type*} [hF : Field F] [hA : AddCommGroup V] [hM : Module F V] [hD : FiniteDimensional F V]
abbrev dim (A:Submodule F V) : ℕ := Module.finrank F A
structure QRank (r:Submodule F V→ℕ) : Prop where
  bounded : ∀ A, r A ≤ dim A
  monotone : Monotone r
  submodular : ∀A B,r (A ⊔ B)+r (A ⊓ B) ≤ r A+r B

end
end QMatroidConnectivity
namespace FulcherCoordinate
noncomputable section
open Set Module Submodule Matrix
set_option linter.unusedSectionVars false
variable {E J F K:Type*}[hE:Fintype E][hDecE:DecidableEq E][hJ:Fintype J][hDecJ:DecidableEq J][hF:Field F][hK:Field K]
variable {r:ℕ}

/-- Actual image of a base-field vector under the extension-field matrix. -/
def representedVector (f:F→+*K)(a:E→Fin r→K)(u:E→F):Fin r→K :=
  (Matrix.of fun j i=>a i j) *ᵥ (f ∘ u)

def representedRank (f:F→+*K)(a:E→Fin r→K)(U:Submodule F (E→F)):ℕ :=
  finrank K (span K (representedVector f a '' (U:Set (E→F))))

end
end FulcherCoordinate
namespace QFreeProduct
noncomputable section
open Set Submodule Module Matrix QMatroidConnectivity
universe u v w
variable {F:Type u} {E1:Type v} {E2:Type w}
variable [hF:Field F] [hE1:Fintype E1] [hE2:Fintype E2]
variable [hDec1:DecidableEq E1] [hDec2:DecidableEq E2]

def firstSlice (U:Submodule F ((E1→F)×(E2→F))) : Submodule F (E1→F) :=
  U.comap (LinearMap.inl F (E1→F) (E2→F))
def secondProjection (U:Submodule F ((E1→F)×(E2→F))) : Submodule F (E2→F) :=
  U.map (LinearMap.snd F (E1→F) (E2→F))

/-- The literal source rank formula (Alfarano--Byrne--Fulcher Thm3.6). -/
def freeRank (r1:Submodule F (E1→F)→ℕ)(r2:Submodule F (E2→F)→ℕ)
    (U:Submodule F ((E1→F)×(E2→F))):ℕ :=
  r1 (firstSlice U)+r2 (secondProjection U)+
    min (r1 ⊤-r1 (firstSlice U)) (dim (secondProjection U)-r2 (secondProjection U))

/-- Ground-space representation via an actual matrix over a finite extension. -/
def representedRank {K:Type u}[hK:Field K]{r:ℕ}(f:F→+*K)(a:E1→Fin r→K)
    (U:Submodule F (E1→F)):ℕ := FulcherCoordinate.representedRank f a U

/-- Entrywise field embedding of a coordinate vector. -/
def embedded {K:Type u}[hK:Field K](f:F→+*K)(v:E1→F):E1→K := f∘v

def matrixImage {K:Type u}[hK:Field K]{r:ℕ}(a:E1→Fin r→K)(v:E1→K):Fin r→K :=
  (Matrix.of fun j i=>a i j)*ᵥ v

/-- Actual upper triangular block representation over the extension field. -/
def blockImage {K:Type u}[hK:Field K]{r1 r2:ℕ}(f:F→+*K)
    (a:E1→Fin r1→K)(b:E2→Fin r2→K)(T:E2→Fin r1→K)
    (v:(E1→F)×(E2→F)) : (Fin r1→K)×(Fin r2→K) :=
  (matrixImage a (embedded f v.1)+matrixImage T (embedded f v.2),
    matrixImage b (embedded f v.2))

def blockRank {K:Type u}[hK:Field K]{r1 r2:ℕ}(f:F→+*K)
    (a:E1→Fin r1→K)(b:E2→Fin r2→K)(T:E2→Fin r1→K)
    (U:Submodule F ((E1→F)×(E2→F))):ℕ :=
  finrank K (span K (blockImage f a b T '' (U:Set _)))

end
end QFreeProduct
namespace QFreeProduct
noncomputable section
open Set Submodule Module Matrix
set_option linter.unusedSectionVars false
universe u
variable {F K:Type u} [hF:Field F][hK:Field K]
variable {E1 E2:Type*}[hE1:Fintype E1][hDec1:DecidableEq E1][hE2:Fintype E2][hDec2:DecidableEq E2]
variable {r1 r2:ℕ}

def inputSplit : (E1⊕E2→F)≃ₗ[F] (E1→F)×(E2→F) :=
  LinearEquiv.sumArrowLequivProdArrow E1 E2 F F

def outputSplit : (Fin (r1+r2)→K)≃ₗ[K] (Fin r1→K)×(Fin r2→K) :=
  (LinearEquiv.funCongrLeft K K finSumFinEquiv).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin r1) (Fin r2) K K)

/-- The literal upper-triangular block matrix, stored as its labelled columns
with rows flattened to Fin (r1+r2). -/
def combinedColumns (a:E1→Fin r1→K)(b:E2→Fin r2→K)(T:E2→Fin r1→K):
    E1⊕E2→Fin (r1+r2)→K := fun e j =>
  Sum.elim (fun i=>Sum.elim (fun x=>a x i) (fun y=>T y i) e)
    (fun i=>Sum.elim (fun _x=>0) (fun y=>b y i) e) (finSumFinEquiv.symm j)

end
end QFreeProduct
namespace QFreeProduct
noncomputable section
open Set Module Submodule Matrix QMatroidConnectivity
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
universe u v w
variable {F K1 K2:Type u}[hF:Field F][hK1:Field K1][hK2:Field K2]
variable [hFiniteF:Fintype F][hFinite1:Finite K1][hFinite2:Finite K2]
variable {E1:Type v}{E2:Type w}[hE1:Fintype E1][hDec1:DecidableEq E1]
variable [hE2:Fintype E2][hDec2:DecidableEq E2]
variable {n1 n2:ℕ}

/-- Full answer to the representability closure question for q-matroid free
products, with literal source matrices. The chosen triangular block matrix
has the correct rank on all subspaces simultaneously, and full row rank. -/
theorem alfarano_byrne_fulcher_free_product_matrix
    (f1:F→+*K1)(f2:F→+*K2)(a:E1→Fin n1→K1)(b:E2→Fin n2→K2)
    (r1:Submodule F (E1→F)→ℕ)(r2:Submodule F (E2→F)→ℕ)
    (h1:∀ U,representedRank f1 a U=r1 U)(h2:∀ U,representedRank f2 b U=r2 U)
    (hfull1:n1=r1 ⊤)(hfull2:n2=r2 ⊤) :
    QRank (freeRank r1 r2) ∧
    ∃ (L:Type u) (hL:Field L), letI : Field L:=hL
      Finite L ∧ ∃ g1:K1→+*L,∃ g2:K2→+*L,
        g1.comp f1=g2.comp f2 ∧
        ∃ T:E2→Fin n1→L,
          representedRank (g1.comp f1) (combinedColumns (fun e i=>g1 (a e i))
            (fun e i=>g2 (b e i)) T) ⊤=n1+n2 ∧
          ∀ U:Submodule F ((E1→F)×(E2→F)),
            representedRank (g1.comp f1) (combinedColumns (fun e i=>g1 (a e i))
              (fun e i=>g2 (b e i)) T) (U.comap inputSplit.toLinearMap)=
                freeRank r1 r2 U := by sorry
end
end QFreeProduct

namespace QFreeProduct
noncomputable section
open Set Submodule Module Matrix LinearMap QMatroidConnectivity
set_option linter.unusedSectionVars false
universe u
variable {F K:Type u}[hF:Field F][hK:Field K]
variable {E1 E2:Type*}[hE1:Fintype E1][hDec1:DecidableEq E1][hE2:Fintype E2][hDec2:DecidableEq E2]
variable {n1 n2:ℕ}
variable (f:F→+*K)(a:E1→Fin n1→K)(b:E2→Fin n2→K)(T:E2→Fin n1→K)
def leftAmbient : Submodule K ((Fin n1→K)×(Fin n2→K)) :=
  (LinearMap.snd K (Fin n1→K) (Fin n2→K)).ker


end
end QFreeProduct

namespace QFreeProduct
noncomputable section
open Set Submodule Module Matrix LinearMap QMatroidConnectivity
set_option linter.unusedSectionVars false
universe u
variable {F K:Type u}[hF:Field F][hK:Field K]
variable {E1 E2:Type*}[hE1:Fintype E1][hDec1:DecidableEq E1][hE2:Fintype E2][hDec2:DecidableEq E2]
variable {n1 n2:ℕ}
variable (f:F→+*K)(a:E1→Fin n1→K)(b:E2→Fin n2→K)(T:E2→Fin n1→K)
abbrev uniformRank {V:Type*}[hA:AddCommGroup V][hM:Module F V] (k:ℕ) (U:Submodule F V):ℕ :=
  min k (finrank F U)


end
end QFreeProduct

namespace QFreeProduct
noncomputable section
open Set Submodule Module Matrix LinearMap QMatroidConnectivity
set_option linter.unusedSectionVars false
universe u
variable {F K:Type u}[hF:Field F][hK:Field K]
variable {E1 E2:Type*}[hE1:Fintype E1][hDec1:DecidableEq E1][hE2:Fintype E2][hDec2:DecidableEq E2]
variable {n1 n2:ℕ}
variable (f:F→+*K)(a:E1→Fin n1→K)(b:E2→Fin n2→K)(T:E2→Fin n1→K)
def qSystemImage : Set ((Fin n1→K)×(Fin n2→K)) :=
  range (blockImage f a b T)

/-- The source's evasiveness condition, in its equivalent finite-cardinality
form: every K-hyperplane H avoiding the distinguished left K-subspace meets
the q-system in at most q^(k−1) vectors. -/
def EvasiveQSystem [hFiniteF:Fintype F] : Prop :=
  ∀H:Submodule K ((Fin n1→K)×(Fin n2→K)),
    finrank K H+1=n1+n2 →
    ¬leftAmbient (K:=K) (n1:=n1) (n2:=n2)≤H →
      ((H:Set _) ∩ qSystemImage f a b T).ncard ≤ (Fintype.card F)^(n1+n2-1)


end
end QFreeProduct

namespace QFreeProduct
noncomputable section
open Set Submodule Module Matrix LinearMap QMatroidConnectivity
set_option linter.unusedSectionVars false
universe u
variable {F K:Type u}[hF:Field F][hK:Field K]
variable {E1 E2:Type*}[hE1:Fintype E1][hDec1:DecidableEq E1][hE2:Fintype E2][hDec2:DecidableEq E2]
variable {n1 n2:ℕ}
variable (f:F→+*K)(a:E1→Fin n1→K)(b:E2→Fin n2→K)(T:E2→Fin n1→K)
/-- Alfarano--Byrne--Fulcher, §6(3): the evasiveness necessary condition of
Theorem 85 (published EJC version) is also sufficient, over the very same
field and for arbitrary ranks of the uniform factor representations. -/
theorem evasive_uniform_free_product_iff [hFiniteF:Fintype F]
    (hn1:0<n1)(hn2:0<n2)
    (hfull1:n1≤Fintype.card E1)(hfull2:n2≤Fintype.card E2)
    (h1:∀U,representedRank f a U=uniformRank n1 U)
    (h2:∀U,representedRank f b U=uniformRank n2 U) :
    EvasiveQSystem f a b T ↔
      ∀U:Submodule F ((E1→F)×(E2→F)),
        blockRank f a b T U=freeRank (uniformRank n1) (uniformRank n2) U := by
  sorry

end
end QFreeProduct
