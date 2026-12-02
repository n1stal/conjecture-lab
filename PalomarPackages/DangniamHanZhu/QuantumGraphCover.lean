module
public import QuantumGraph
@[expose] public section
namespace QuantumCover
noncomputable section
open Finset LinearMap
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {d:ℕ}

def paramX (O:DotIso (Site d)):EndVec (Site d) :=
  O.val.toLinearMap.comp (blockMask d 0+blockMask d 2)
def paramZ (O:DotIso (Site d)):EndVec (Site d) :=
  O.val.toLinearMap.comp (blockMask d 1+blockMask d 2)

theorem param_joint (O:DotIso (Site d)) (x:Vec (Site d))
    (hx:paramX O x=0) (hz:paramZ O x=0):x=0 := by
  have hx' : blockMask d 0 x+blockMask d 2 x=0 := by
    apply O.val.injective
    rw [map_zero]
    exact hx
  have hz' : blockMask d 1 x+blockMask d 2 x=0 := by
    apply O.val.injective
    rw [map_zero]
    exact hz
  ext v
  have hxv:=congrFun hx' v
  have hzv:=congrFun hz' v
  have hh:v.1=0∨v.1=1∨v.1=2:=by omega
  rcases hh with h|h|h
  · simpa [Pi.add_apply,blockMask_apply,h] using hxv
  · simpa [Pi.add_apply,blockMask_apply,h] using hzv
  · simpa [Pi.add_apply,blockMask_apply,h] using hxv

theorem param_isotropic (O:DotIso (Site d)):isotropicPair (paramX O) (paramZ O) := by
  intro x y
  change dotForm (O.val (blockMask d 0 x+blockMask d 2 x)) (O.val (blockMask d 1 y+blockMask d 2 y))+
    dotForm (O.val (blockMask d 1 x+blockMask d 2 x)) (O.val (blockMask d 0 y+blockMask d 2 y))=0
  rw [O.property,O.property]
  simp only [dot_apply,Pi.add_apply,blockMask_apply,←sum_add_distrib]
  apply sum_eq_zero
  intro v _
  have hh:v.1=0∨v.1=1∨v.1=2:=by omega
  rcases hh with h|h|h <;> simp [h,zmod2_add_self]

theorem erase_0 (x:Vec (Site d)):x+blockMask d 0 x=blockMask d 1 x+blockMask d 2 x := by
  ext v
  have hh:v.1=0∨v.1=1∨v.1=2:=by omega
  rcases hh with h|h|h <;> simp [Pi.add_apply,blockMask_apply,h,zmod2_add_self]

theorem erase_1 (x:Vec (Site d)):x+blockMask d 1 x=blockMask d 0 x+blockMask d 2 x := by
  ext v
  have hh:v.1=0∨v.1=1∨v.1=2:=by omega
  rcases hh with h|h|h <;> simp [Pi.add_apply,blockMask_apply,h,zmod2_add_self]

theorem erase_2 (x:Vec (Site d)):x+blockMask d 2 x=
    (blockMask d 0 x+blockMask d 2 x)+(blockMask d 1 x+blockMask d 2 x) := by
  ext v
  have hh:v.1=0∨v.1=1∨v.1=2:=by omega
  rcases hh with h|h|h <;> simp [Pi.add_apply,blockMask_apply,h,zmod2_add_self]

theorem axis_param (O:DotIso (Site d)) (x:Vec (Site d)) (m:Fin 3) (v:Site d):
    axis m (paramX O x v) (paramZ O x v)=O.val (x+blockMask d m x) v := by
  have h:m=0∨m=1∨m=2:=by omega
  rcases h with h|h|h
  · subst m
    rw [erase_0]
    rfl
  · subst m
    rw [erase_1]
    rfl
  · subst m
    rw [erase_2,map_add]
    rfl

theorem test_pair_eq (O:DotIso (Site d)) (m:Setting (Site d)):
    test O m=pairTest (paramX O) (paramZ O) m := by
  ext x
  rw [mem_test,mem_pairTest]
  simp only [axis_param]

theorem graph_realization (O:DotIso (Site d)):
    ∃ (G:SimpleGraph (Site d)) (e:Vec (Site d)≃ₗ[K] Vec (Site d))
      (r:Setting (Site d)≃Setting (Site d)),
      (∀ m,(test O m).map e.toLinearMap=graphTest G (r m)) ∧
      (∀ a b c,TwoBasis a b c ↔ TwoBasis (r a) (r b) (r c)) := by
  obtain ⟨G,e,b,a,h⟩:=graph_realize_pair (paramX O) (paramZ O) (param_joint O) (param_isotropic O)
  refine ⟨G,e,relabelSetting b a,?_,?_⟩
  · intro m; rw [test_pair_eq]; exact h m
  · intro u v w
    simp only [TwoBasis,relabel_inj]

theorem covers_realize (O:DotIso (Site d)) (G:SimpleGraph (Site d))
    (e:Vec (Site d)≃ₗ[K] Vec (Site d)) (r:Setting (Site d)≃Setting (Site d))
    (h:∀m,(test O m).map e.toLinearMap=graphTest G (r m)) (a b c:Setting (Site d)):
    Covers O a b c ↔ graphCovers G (r a) (r b) (r c) := by
  unfold Covers graphCovers
  have he:(test O a⊔test O b⊔test O c).map e.toLinearMap =
      graphTest G (r a)⊔graphTest G (r b)⊔graphTest G (r c):=by
    rw [Submodule.map_sup,Submodule.map_sup,h,h,h]
  have htop:(⊤:Submodule K (Vec (Site d))).map e.toLinearMap=⊤ := by
    rw [Submodule.map_top,LinearMap.range_eq_top]
    exact e.surjective
  constructor
  · intro hab; rw [←he,hab,htop]
  · intro hab
    apply Submodule.map_injective_of_injective (f:=e.toLinearMap) e.injective
    rw [he,hab,htop]

-- Exact actual simple-graph refutation of the equality of local cover and
-- two-local-basis cover numbers, given the verified dimension criterion.
theorem actual_graph_refutation (O:DotIso (Site d)) (hd:0<d) (hg:GoodDim O):
    ∃ G:SimpleGraph (Site d),
      (∃ a b c,graphCovers G a b c) ∧
      ∀ a b c,TwoBasis a b c→¬graphCovers G a b c := by
  obtain ⟨G,e,r,hTest,hTwo⟩:=graph_realization O
  obtain ⟨⟨a,b,c,h⟩,hn⟩:=abstract_refutation O hd hg
  refine ⟨G,⟨r a,r b,r c,(covers_realize O G e r hTest a b c).1 h⟩,?_⟩
  intro u v w htwo hcover
  have htwo' : TwoBasis (r.symm u) (r.symm v) (r.symm w) :=
    (hTwo _ _ _).2 (by simpa using htwo)
  have hcover' : Covers O (r.symm u) (r.symm v) (r.symm w) :=
    (covers_realize O G e r hTest _ _ _).2 (by simpa using hcover)
  exact hn _ _ _ htwo' hcover'

theorem conditional_graph_refutation (O:DotIso (Site d)) (hd:0<d)
    (hp:GoodProjection O) (hb:GoodBalanced O):
    ∃ G:SimpleGraph (Site d),
      (∃ a b c,graphCovers G a b c) ∧
      ∀ a b c,TwoBasis a b c→¬graphCovers G a b c :=
  actual_graph_refutation O hd (goodDim_of_bounds O hp hb)

#print axioms conditional_graph_refutation
end
end QuantumCover
