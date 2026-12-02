module
public import LinearCover
public import Mathlib.LinearAlgebra.Dual.Lemmas
@[expose] public section
namespace QDirectSum
noncomputable section
open Set Submodule Module
set_option linter.unusedSectionVars false
variable {K V : Type*}[hFieldK:Field K][hAddV:AddCommGroup V][hModuleKV:Module K V][hDimKV:FiniteDimensional K V]

theorem linear_nonzero_on_generators (X:Set V)(l:V→ₗ[K]K)
    (h:∃x∈span K X,l x≠0):∃x∈X,l x≠0 := by
  by_contra hn
  push Not at hn
  have hs:span K X≤l.ker:=span_le.mpr hn
  obtain ⟨x,hx,hne⟩:=h
  exact hne (hs hx)

/-- A finite cover by linear hulls, each with rich actual points. -/
def LinearComponentCover (X:Set V)(C:Finset (Submodule K V)):Prop :=
  (∀L∈C,span K (X∩(L:Set V))=L ∧ LinearlyRich (K:=K) (X∩(L:Set V))) ∧
  ∀x∈X,∃L∈C,x∈L

theorem finite_linear_component_cover (X:Set V) :
    ∃C:Finset (Submodule K V),LinearComponentCover X C := by
  classical
  obtain ⟨T,hT,hcover⟩:=finite_rich_cover (K:=K) X
  refine ⟨T.image (span K),?_,?_⟩
  · intro L hL
    obtain ⟨Y,hY,rfl⟩:=Finset.mem_image.mp hL
    obtain ⟨hy,hR⟩:=hT Y hY
    have hs:Y⊆X∩(span K Y:Set V):=fun y yy=>⟨hy yy,subset_span yy⟩
    refine ⟨le_antisymm (span_le.mpr inter_subset_right) (span_mono hs),?_⟩
    intro D hD
    obtain ⟨x,hx,hxn⟩:=hR D (by
      intro l hl
      obtain ⟨z,hz,hn⟩:=hD l hl
      exact linear_nonzero_on_generators Y l ⟨z,hz.2,hn⟩)
    exact ⟨x,hs hx,hxn⟩
  · intro x hx
    obtain ⟨Y,hy,hxy⟩:=hcover x hx
    exact ⟨span K Y,Finset.mem_image_of_mem _ hy,subset_span hxy⟩

theorem separating_linear (L:Submodule K V)(x:V)(hx:x∉L):
    ∃l:V→ₗ[K]K,(∀z∈L,l z=0)∧l x≠0 := by
  have hne:L.mkQ x≠0:=by simpa using hx
  obtain ⟨l,hl⟩:=Projective.exists_dual_ne_zero K hne
  refine ⟨l.comp L.mkQ,?_,hl⟩
  intro z hz
  change l (Submodule.Quotient.mk z)=0
  rw [(Submodule.Quotient.mk_eq_zero L).mpr hz]
  exact map_zero _

/-- Every rich hull must be contained in one member of any other finite
linear cover. Thus maximal components are intrinsic (independent of decomposition). -/
theorem rich_hull_contained {X Y:Set V}(hy:LinearlyRich (K:=K) Y)(hYX:Y⊆X)
    (C:Finset (Submodule K V))(hC:∀x∈X,∃L∈C,x∈L):
    ∃L∈C,span K Y≤L := by
  classical
  by_contra hn
  push Not at hn
  have hbad:∀L∈C,∃l:V→ₗ[K]K,(∀z∈L,l z=0) ∧ ∃y∈Y,l y≠0 := by
    intro L hL
    have hb : ¬∀x∈span K Y,x∈L := hn L hL
    push Not at hb
    obtain ⟨x,hx,hn⟩:=hb
    obtain ⟨l,hl,hlx⟩:=separating_linear L x hn
    exact ⟨l,hl,linear_nonzero_on_generators Y l ⟨x,hx,hlx⟩⟩
  choose l hl using hbad
  let lf : {L // L∈C}→V→ₗ[K]K:=fun L=>l L.val L.property
  obtain ⟨y,hyY,hyn⟩:=rich_avoid_family hy lf (fun L=>(hl L.val L.property).2)
  obtain ⟨L,hL,hyL⟩:=hC y (hYX hyY)
  exact hyn ⟨L,hL⟩ ((hl L hL).1 y hyL)

variable {W:Type*}[hAddW:AddCommGroup W][hModuleKW:Module K W][hDimKW:FiniteDimensional K W]
theorem bilinear_nonzero_on_generators (X:Set V)(Y:Set W)
    (B:V→ₗ[K] W→ₗ[K] K)(h:∃x∈span K X,∃ y∈span K Y,B x y≠0):
    ∃x∈X,∃y∈Y,B x y≠0 := by
  obtain ⟨x,hx,y,hy,hne⟩:=h
  obtain ⟨x',hx',hn'⟩:=linear_nonzero_on_generators X (B.flip y) ⟨x,hx,hne⟩
  obtain ⟨y',hy',hn''⟩:=linear_nonzero_on_generators Y (B x') ⟨y,hy,hn'⟩
  exact ⟨x',hx',y',hy',hn''⟩

/-- Finite simultaneous bilinear nonvanishing on linearly rich sets reduces
to the individual linear hull test. The type J i allows multiple alternative minors. -/
theorem rich_bilinear_test {X:Set V}{Y:Set W}
    (hX:LinearlyRich (K:=K) X)(hY:LinearlyRich (K:=K) Y)
    {I:Type*}[Fintype I]{J:I→Type*}(B:(i:I)→J i→V→ₗ[K] W→ₗ[K] K)
    (h:∀i,∃j:J i,∃x∈span K X,∃y∈span K Y,B i j x y≠0):
    ∃x∈X,∃y∈Y,∀i,∃j:J i,B i j x y≠0 := by
  classical
  have h':∀i,∃j:J i,∃x∈X,∃y∈Y,B i j x y≠0 := by
    intro i
    obtain ⟨j,hj⟩:=h i
    exact ⟨j,bilinear_nonzero_on_generators X Y (B i j) hj⟩
  choose j x hx y hy hn using h'
  obtain ⟨a,ha,han⟩:=rich_avoid_family hX (fun i=>(B i (j i)).flip (y i))
    (fun i=>⟨x i,hx i,hn i⟩)
  obtain ⟨b,hb,hbn⟩:=rich_avoid_family hY (fun i=>B i (j i) a)
    (fun i=>⟨y i,hy i,han i⟩)
  exact ⟨a,ha,b,hb,fun i=>⟨j i,hbn i⟩⟩

/-- Exact compositional criterion for all finite families of bilinear tests. -/
theorem component_bilinear_test (X:Set V)(Y:Set W)
    (C:Finset (Submodule K V))(D:Finset (Submodule K W))
    (hC:LinearComponentCover X C)(hD:LinearComponentCover Y D)
    {I:Type*}[Fintype I]{J:I→Type*}(B:(i:I)→J i→V→ₗ[K] W→ₗ[K] K) :
    (∃x∈X,∃y∈Y,∀i,∃j:J i,B i j x y≠0) ↔
    ∃L∈C,∃M∈D,∀i,∃j:J i,∃x∈L,∃y∈M,B i j x y≠0 := by
  constructor
  · rintro ⟨x,hx,y,hy,h⟩
    obtain ⟨L,hL,hxL⟩:=hC.2 x hx
    obtain ⟨M,hM,hyM⟩:=hD.2 y hy
    exact ⟨L,hL,M,hM,fun i=>by obtain ⟨j,hj⟩:=h i; exact ⟨j,x,hxL,y,hyM,hj⟩⟩
  · rintro ⟨L,hL,M,hM,h⟩
    obtain ⟨hLs,hLr⟩:=hC.1 L hL
    obtain ⟨hMs,hMr⟩:=hD.1 M hM
    obtain ⟨x,hx,y,hy,hxy⟩:=rich_bilinear_test hLr hMr B (by rw [hLs,hMs]; exact h)
    exact ⟨x,hx.1,y,hy.1,hxy⟩

#print axioms finite_linear_component_cover
#print axioms rich_hull_contained
#print axioms component_bilinear_test
end
end QDirectSum
