module
public import PerSubspace
public import FreeRankFidelity
public import Mathlib.LinearAlgebra.Dimension.Free
@[expose] public section
namespace QFreeProduct
noncomputable section
open Set Submodule Module Matrix LinearMap QMatroidConnectivity
set_option linter.unusedSectionVars false
universe u
variable {F K:Type u}[hF:Field F][hK:Field K]

/-- A subspace missing a prescribed subspace lies in a hyperplane still
missing the prescribed subspace. -/
theorem exists_hyperplane_avoiding {V:Type*}[AddCommGroup V][Module K V][Module.Finite K V]
    (W E:Submodule K V)(h:¬E≤W) :
    ∃H:Submodule K V, W≤H ∧ ¬E≤H ∧ finrank K H + 1 = finrank K V := by
  classical
  obtain ⟨v,hv,hvW⟩ : ∃v∈E,v∉W := by
    by_contra! hn
    exact h (fun v hv=>hn v hv)
  let x := W.mkQ v
  have hx:x≠0 := by
    intro hz
    apply hvW
    rw [←Submodule.ker_mkQ W,LinearMap.mem_ker]
    exact hz
  let b := Module.finBasis K (V ⧸ W)
  obtain ⟨i,hi⟩ : ∃i,b.repr x i≠0 := by
    by_contra! h
    apply hx
    apply b.repr.injective
    ext i
    simpa using h i
  let φ : V →ₗ[K] K := (b.coord i).comp W.mkQ
  have hvφ:φ v≠0 := hi
  have hs:Function.Surjective φ := by
    intro t
    refine ⟨(t/(φ v)) • v,?_⟩
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hvφ]
  have hdim := φ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_self] at hdim
  refine ⟨φ.ker,?_,?_,by omega⟩
  · intro w hw
    change b.coord i (W.mkQ w)=0
    have hx : W.mkQ w=0 := by
      rw [←LinearMap.mem_ker,Submodule.ker_mkQ]
      exact hw
    rw [hx,map_zero]
  · intro H
    exact hvφ (H hv)

variable {E1 E2:Type*}[hE1:Fintype E1][hDec1:DecidableEq E1][hE2:Fintype E2][hDec2:DecidableEq E2]

theorem slice_dim_add_projection (U:Submodule F ((E1→F)×(E2→F))) :
    finrank F (firstSlice U) + finrank F (secondProjection U) = finrank F U := by
  let L := (LinearMap.snd F (E1→F) (E2→F)).domRestrict U
  have hr:L.range=secondProjection U := by
    rw [LinearMap.range_domRestrict]
    rfl
  let g : firstSlice U →ₗ[F] L.ker :=
    (((LinearMap.inl F (E1→F) (E2→F)).comp (firstSlice U).subtype).codRestrict U
      (fun x=>x.property)).codRestrict L.ker (fun _=>rfl)
  have hg : Function.Bijective g := by
    constructor
    · intro x y h
      apply Subtype.ext
      exact congrArg (fun z:L.ker=>z.val.val.1) h
    · intro x
      have hx:x.val.val.2=0 := x.property
      have hmem:(x.val.val.1,(0:E2→F))∈U := by
        rw [←hx]
        exact x.val.property
      refine ⟨⟨x.val.val.1,hmem⟩,?_⟩
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext rfl hx.symm
  have heq:finrank F (firstSlice U)=finrank F L.ker := (LinearEquiv.ofBijective g hg).finrank_eq
  have h:=L.finrank_range_add_finrank_ker
  rw [hr,←heq,Nat.add_comm] at h
  exact h

variable {n1 n2:ℕ}
variable (f:F→+*K)(a:E1→Fin n1→K)(b:E2→Fin n2→K)(T:E2→Fin n1→K)

def leftAmbient : Submodule K ((Fin n1→K)×(Fin n2→K)) :=
  (LinearMap.snd K (Fin n1→K) (Fin n2→K)).ker

theorem leftAmbient_rank : finrank K (leftAmbient (K:=K) (n1:=n1) (n2:=n2))=n1 := by
  unfold leftAmbient
  rw [←LinearMap.range_inl]
  let L:= LinearMap.inl K (Fin n1→K) (Fin n2→K)
  have h:Function.Injective L := fun x y h=>congrArg Prod.fst h
  exact (LinearEquiv.ofInjective L h).finrank_eq.symm.trans (Module.finrank_fin_fun K)

theorem projection_span_eq (U:Submodule F ((E1→F)×(E2→F))) :
    (semilinearImage (blockSemilinear f a b T) U).map
      (LinearMap.snd K (Fin n1→K) (Fin n2→K)) =
      span K (factorSemilinear f b '' (secondProjection U:Set _)) := by
  unfold semilinearImage
  rw [Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨x,⟨v,hv,rfl⟩,rfl⟩
    refine ⟨v.2,⟨v,hv,rfl⟩,?_⟩
    rfl
  · rintro ⟨x,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨blockSemilinear f a b T v,⟨v,hv,rfl⟩,rfl⟩

/-- A full-product-space span of deficient rank cannot both contain the
left ambient summand and project onto the full right ambient summand. -/
theorem contains_left_and_projects_top {V W:Type*}[AddCommGroup V][Module K V]
    [AddCommGroup W][Module K W]
    (P:Submodule K (V×W))
    (hleft:(LinearMap.inl K V W).range≤P)
    (hright:P.map (LinearMap.snd K V W)=⊤) : P=⊤ := by
  apply top_unique
  intro x _
  have hx:x.2∈P.map (LinearMap.snd K V W) := by rw [hright]; trivial
  obtain ⟨y,hy,he⟩:=hx
  have hz:(x.1-y.1, (0:W))∈P:=hleft ⟨x.1-y.1,rfl⟩
  have hsum:=P.add_mem hz hy
  change y.2=x.2 at he
  convert hsum using 1
  exact Prod.ext (by simp) (by simpa using he.symm)

#print axioms exists_hyperplane_avoiding
#print axioms projection_span_eq
end
end QFreeProduct
