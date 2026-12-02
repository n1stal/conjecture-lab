module
public import DirectRank
@[expose] public section
namespace QDirectSum
noncomputable section
open Set Submodule Module QMatroidConnectivity QFreeProduct
set_option linter.unusedSectionVars false
universe u
variable {F K:Type u}[hFieldF:Field F][hFieldK:Field K] {V W A B:Type*}
variable [hAddV:AddCommGroup V][hModuleFV:Module F V][hDimFV:FiniteDimensional F V]
variable [hAddW:AddCommGroup W][hModuleFW:Module F W][hDimFW:FiniteDimensional F W]
variable [hAddA:AddCommGroup A][hModuleKA:Module K A][hDimKA:FiniteDimensional K A]
variable [hAddB:AddCommGroup B][hModuleKB:Module K B][hDimKB:FiniteDimensional K B]
variable {f:F→+*K}

/-- Block diagonal semilinear map, preserving the summand coordinates. -/
def pairMap (a:V→ₛₗ[f]A)(b:W→ₛₗ[f]B):V×W→ₛₗ[f]A×B where
  toFun x:=(a x.1,b x.2)
  map_add' x y:=by simp
  map_smul' c x:=by simp

theorem pairMap_apply (a:V→ₛₗ[f]A)(b:W→ₛₗ[f]B)(x:V×W):
    pairMap a b x=(a x.1,b x.2):=rfl

theorem pair_image_le (a:V→ₛₗ[f]A)(b:W→ₛₗ[f]B)(X:Submodule F (V×W)):
    semilinearImage (pairMap a b) X≤
      (semilinearImage a (firstProj X)).prod (semilinearImage b (secondProj X)) := by
  apply span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨subset_span ⟨x.1,⟨x,hx,rfl⟩,rfl⟩,subset_span ⟨x.2,⟨x,hx,rfl⟩,rfl⟩⟩

theorem pair_rank_upper (a:V→ₛₗ[f]A)(b:W→ₛₗ[f]B)
    (r:Submodule F V→ℕ)(s:Submodule F W→ℕ)
    (hr:∀X,dim (semilinearImage a X)=r X)(hs:∀X,dim (semilinearImage b X)=s X)
    (U:Submodule F (V×W)):
    dim (semilinearImage (pairMap a b) U)≤directRank r s U := by
  obtain ⟨X,hX,hmin⟩:=directRank_attains r s U
  have hdim:dim X≤dim U:=Submodule.finrank_mono hX
  have hinc:=FulcherCoord.rank_dim_increment (semilinear_qrank (pairMap a b)) hX
  have hp:dim (semilinearImage (pairMap a b) X)≤
      dim ((semilinearImage a (firstProj X)).prod
        (semilinearImage b (secondProj X))):=
    Submodule.finrank_mono (pair_image_le a b X)
  rw [dim_prod,hr,hs] at hp
  rw [hmin,candidate]
  omega

#print axioms pair_rank_upper
end
end QDirectSum
