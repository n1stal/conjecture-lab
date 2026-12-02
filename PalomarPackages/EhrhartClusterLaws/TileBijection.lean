module
public import AdaptedReduction
@[expose] public section
open Set Matrix Module Finset MeasureTheory
namespace EhrhartCluster
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {M:Submodule ℤ (ι→ℤ)}{r:ℕ}
variable (s:Basis.SmithNormalForm M ι r)
variable (G:AddSubgroup (UnitAddTorus ι))(a:Fin r→ℤ)(t:freeIndex s→ℝ)(C:Set (freeIndex s→ℝ))
def tilePoints:= {v:freeIndex s→ℝ //v∈C ∧ v∈boxIoc t ∧ reduceTor ((adaptEquiv s).symm (zcast a,v))∈G}
def tileClasses:={g:G // (relocate s G g).1=baseClass s a ∧ cubeLift t (relocate s G g).2∈C}
theorem emb_injective:Function.Injective (embedMixed s):=fun _ _ h=>(mixedEquiv s).injective (Subtype.ext h)
noncomputable def tileBijection (sub:G≤annihilator M):tilePoints s G a t C ≃ tileClasses s G a t C:=by
  let f:(v:tilePoints s G a t C)→G:=fun v=>⟨reduceTor ((adaptEquiv s).symm (zcast a,v.val)),v.property.2.2⟩
  have E(v:tilePoints s G a t C):relocate s G (f v)=(baseClass s a,reduceTor v.val):=by
    apply emb_injective
    rw [embed_relocate s G sub]
    exact adapt_reduce s _ _
  let h:(v:tilePoints s G a t C)→tileClasses s G a t C:=fun v=>⟨f v,by
    rw [E,cubeLift_reduce _ _ v.property.2.1];exact ⟨rfl,v.property.1⟩⟩
  have E2(g:G)(hg:(relocate s G g).1=baseClass s a):reduceTor ((adaptEquiv s).symm (zcast a,cubeLift t (relocate s G g).2))=g.val:=by
    rw [adapt_reduce,reduce_cubeLift,←hg,Prod.mk.eta,embed_relocate s G sub]
  let inv:(g:tileClasses s G a t C)→tilePoints s G a t C:=fun g=>
    ⟨cubeLift t (relocate s G g.val).2,⟨g.property.2,cubeLift_inside _ _,by
      rw [E2 g.val g.property.1];exact g.val.property⟩⟩
  exact {
    toFun:=h,invFun:=inv
    left_inv:=fun v=>Subtype.ext (show cubeLift t (relocate s G (f v)).2=v.val by
      rw [E,cubeLift_reduce _ _ v.property.2.1])
    right_inv:=fun g=>Subtype.ext (Subtype.ext (show
        reduceTor ((adaptEquiv s).symm (zcast a,cubeLift t (relocate s G g.val).2))=g.val.val by
      exact E2 g.val g.property.1))}
#print axioms tileBijection
end EhrhartCluster
