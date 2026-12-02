module
public import UniformExtension
public import CommonExtension
@[expose] public section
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

/-- Arbitrary representable q-matroids have a representable free product:
given the actual factor representations over possibly different finite
extensions, there is a common further extension and one upper block
realizing the exact free-product rank on every base-field subspace. -/
theorem free_product_representable (f1:F→+*K1)(f2:F→+*K2)
    (a:E1→Fin n1→K1)(b:E2→Fin n2→K2)
    (r1:Submodule F (E1→F)→ℕ)(r2:Submodule F (E2→F)→ℕ)
    (h1:∀ U,representedRank f1 a U=r1 U)(h2:∀ U,representedRank f2 b U=r2 U)
    (hfull1:n1=r1 ⊤) :
    ∃ (L:Type u) (hL:Field L), letI : Field L:=hL
      Finite L ∧ ∃ g1:K1→+*L,∃ g2:K2→+*L,
        g1.comp f1=g2.comp f2 ∧
        ∃ T:E2→Fin n1→L,∀ U:Submodule F ((E1→F)×(E2→F)),
          blockRank (g1.comp f1) (fun e i=>g1 (a e i)) (fun e i=>g2 (b e i)) T U=
            freeRank r1 r2 U := by
  obtain ⟨K,hK,hKfinite,g1,g2,hEq⟩:=common_finite_extension f1 f2
  let : Field K:=hK
  let : Finite K:=hKfinite
  let a':E1→Fin n1→K:=fun e i=>g1 (a e i)
  let b':E2→Fin n2→K:=fun e i=>g2 (b e i)
  have h1':∀ U,representedRank (g1.comp f1) a' U=r1 U:=by
    intro U
    rw [representedRank_basechange,h1]
  have h2':∀ U,representedRank (g1.comp f1) b' U=r2 U:=by
    intro U
    rw [hEq,representedRank_basechange,h2]
  obtain ⟨L,hfinite,T,hT⟩:=uniform_extension (g1.comp f1) a' b' r1 r2 h1' h2' hfull1
  let g:K→+*L:=algebraMap K L
  refine ⟨L,inferInstance,hfinite,g.comp g1,g.comp g2,?_,T,?_⟩
  · rw [RingHom.comp_assoc,RingHom.comp_assoc,hEq]
  · intro U
    simpa [a',b',RingHom.comp_assoc,g] using hT U

#print axioms free_product_representable
end
end QFreeProduct
