module
public import QRepresentation
public import RankFlag
public import Mathlib.LinearAlgebra.Basis.VectorSpace
@[expose] public section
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
