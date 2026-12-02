module
public import DirectUpper
@[expose] public section
namespace QDirectSum
noncomputable section
open Set Submodule Module QFreeProduct QMatroidConnectivity LinearMap
set_option linter.unusedSectionVars false
universe u
variable {F K:Type u}[hFieldF:Field F][hFieldK:Field K] {V W Z A B:Type*}
variable [hAddV:AddCommGroup V][hModuleFV:Module F V][hDimFV:FiniteDimensional F V]
variable [hAddW:AddCommGroup W][hModuleFW:Module F W][hDimFW:FiniteDimensional F W]
variable [hAddZ:AddCommGroup Z][hModuleKZ:Module K Z][hDimKZ:FiniteDimensional K Z]
variable [hAddA:AddCommGroup A][hModuleKA:Module K A][hDimKA:FiniteDimensional K A]
variable [hAddB:AddCommGroup B][hModuleKB:Module K B][hDimKB:FiniteDimensional K B]
variable {f:F→+*K}

theorem semilinearImage_comp (L:V→ₛₗ[f]A)(P:A→ₗ[K]B)(U:Submodule F V):
    semilinearImage (P.comp L) U=(semilinearImage L U).map P := by
  unfold semilinearImage
  rw [Submodule.map_span,Set.image_image]
  rfl

theorem semilinearImage_dim_comp (L:V→ₛₗ[f]A)(P:A→ₗ[K]B)(hP:Function.Injective P)
    (U:Submodule F V):
    dim (semilinearImage (P.comp L) U)=dim (semilinearImage L U) := by
  rw [semilinearImage_comp]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective P hP _)).symm

theorem first_side_image (L:V×W→ₛₗ[f]Z)(U:Submodule F V):
    semilinearImage L (U.prod (⊥:Submodule F W))=
      semilinearImage (L.comp (LinearMap.inl F V W)) U := by
  unfold semilinearImage
  congr 1
  ext y
  constructor
  · rintro ⟨⟨v,w⟩,⟨hv,hw⟩,rfl⟩
    have hw0:w=0:=hw
    subst w
    exact ⟨v,hv,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨(v,0),⟨hv,zero_mem _⟩,rfl⟩

theorem second_side_image (L:V×W→ₛₗ[f]Z)(U:Submodule F W):
    semilinearImage L ((⊥:Submodule F V).prod U)=
      semilinearImage (L.comp (LinearMap.inr F V W)) U := by
  unfold semilinearImage
  congr 1
  ext y
  constructor
  · rintro ⟨⟨v,w⟩,⟨hv,hw⟩,rfl⟩
    have hv0:v=0:=hv
    subst v
    exact ⟨w,hw,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨(0,w),⟨zero_mem _,hw⟩,rfl⟩

theorem coordinate_sides_sup :
    ((⊤:Submodule F V).prod (⊥:Submodule F W))⊔((⊥:Submodule F V).prod (⊤:Submodule F W))=⊤ := by
  apply top_unique
  intro x hx
  exact Submodule.mem_sup.mpr ⟨(x.1,0),⟨mem_top,zero_mem _⟩,(0,x.2),⟨zero_mem _,mem_top⟩,by ext <;> simp⟩

theorem linear_add_injective (P Q:Submodule K Z)(h:Disjoint P Q):
    Function.Injective (P.subtype.coprod Q.subtype) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have he : (x.1:Z)+(x.2:Z)=0:=hx
  have hneg:(x.1:Z)=-(x.2:Z):=eq_neg_of_add_eq_zero_left he
  have hmem:(x.1:Z)∈Q:=hneg ▸ neg_mem x.2.property
  have hz:(x.1:Z)=0:=(Submodule.disjoint_def.mp h) (x.1:Z) x.1.property hmem
  have hz2:(x.2:Z)=0:=by rw [hz,zero_add] at he; exact he
  exact Prod.ext (Subtype.ext hz) (Subtype.ext hz2)

def coord_equiv (S:Submodule K Z)(n:ℕ)(hn:dim S=n):S≃ₗ[K](Fin n→K):=by
  classical
  subst n
  exact (Module.finBasis K S).equivFun

/-- Every representation of the direct-sum rank is equivalent to a block
diagonal representation of the two prescribed factor ranks. -/
theorem normalize_representation
    (r:Submodule F V→ℕ)(s:Submodule F W→ℕ)(hr:QRank r)(hs:QRank s)
    (L:V×W→ₛₗ[f]Z)(hL:∀U,dim (semilinearImage L U)=directRank r s U):
    ∃a:V→ₛₗ[f](Fin (r ⊤)→K),∃b:W→ₛₗ[f](Fin (s ⊤)→K),
      (∀U,dim (semilinearImage a U)=r U)∧
      (∀U,dim (semilinearImage b U)=s U)∧
      (∀U,dim (semilinearImage (pairMap a b) U)=directRank r s U) := by
  classical
  let I:Submodule K Z:=semilinearImage (L.comp (LinearMap.inl F V W)) ⊤
  let J:Submodule K Z:=semilinearImage (L.comp (LinearMap.inr F V W)) ⊤
  have hr0:r (⊥:Submodule F V)=0:=by simpa [dim] using hr.bounded (⊥:Submodule F V)
  have hs0:s (⊥:Submodule F W)=0:=by simpa [dim] using hs.bounded (⊥:Submodule F W)
  have hi:dim I=r ⊤:=by
    dsimp [I]
    rw [←first_side_image,hL,directRank_prod hr hs,hs0,add_zero]
  have hj:dim J=s ⊤:=by
    dsimp [J]
    rw [←second_side_image,hL,directRank_prod hr hs,hr0,zero_add]
  have hsup:I⊔J=semilinearImage L ⊤:=by
    dsimp [I,J]
    rw [←first_side_image,←second_side_image,←semilinearImage_sup,coordinate_sides_sup]
  have htop:(⊤:Submodule F (V×W))=(⊤:Submodule F V).prod (⊤:Submodule F W):=by ext; simp
  have htoprank:dim (I⊔J)=r ⊤+s ⊤:=by
    rw [hsup,hL,htop,directRank_prod hr hs]
  have hd:=Submodule.finrank_sup_add_finrank_inf_eq I J
  change dim (I⊔J)+dim (I⊓J)=dim I+dim J at hd
  have hd0:dim (I⊓J)=0:=by omega
  have hdis:Disjoint I J:=disjoint_iff.mpr (Submodule.finrank_eq_zero.mp hd0)
  let a0:V→ₛₗ[f]I:=
    (L.comp (LinearMap.inl F V W)).codRestrict I (fun v=>subset_span ⟨v,mem_top,rfl⟩)
  let b0:W→ₛₗ[f]J:=
    (L.comp (LinearMap.inr F V W)).codRestrict J (fun w=>subset_span ⟨w,mem_top,rfl⟩)
  let ei:=coord_equiv I (r ⊤) hi
  let ej:=coord_equiv J (s ⊤) hj
  let a:V→ₛₗ[f](Fin (r ⊤)→K):=ei.toLinearMap.comp a0
  let b:W→ₛₗ[f](Fin (s ⊤)→K):=ej.toLinearMap.comp b0
  have hA:I.subtype.comp a0=L.comp (LinearMap.inl F V W):=rfl
  have hB:J.subtype.comp b0=L.comp (LinearMap.inr F V W):=rfl
  refine ⟨a,b,?_,?_,?_⟩
  · intro U
    dsimp [a]
    rw [semilinearImage_dim_comp _ _ ei.injective,
      ←semilinearImage_dim_comp a0 I.subtype I.subtype_injective U,
      hA,←first_side_image,hL,directRank_prod hr hs,hs0,add_zero]
  · intro U
    dsimp [b]
    rw [semilinearImage_dim_comp _ _ ej.injective,
      ←semilinearImage_dim_comp b0 J.subtype J.subtype_injective U,
      hB,←second_side_image,hL,directRank_prod hr hs,hr0,zero_add]
  · intro U
    let E:(I×J)≃ₗ[K]((Fin (r ⊤)→K)×(Fin (s ⊤)→K)):=ei.prodCongr ej
    let Wmap:I×J→ₗ[K]Z:=I.subtype.coprod J.subtype
    have hWij:Function.Injective Wmap:=linear_add_injective I J hdis
    have he:pairMap a b=E.toLinearMap.comp (pairMap a0 b0):=rfl
    have hsum:Wmap.comp (pairMap a0 b0)=L:=by
      ext x
      change L (x.1,0)+L (0,x.2)=L x
      rw [←map_add]
      congr 1
      ext <;> simp
    rw [he,semilinearImage_dim_comp _ _ E.injective,
      ←semilinearImage_dim_comp (pairMap a0 b0) Wmap hWij U,hsum,hL]

#print axioms normalize_representation
end
end QDirectSum
