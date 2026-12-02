module
public import DualProjection
public import Mathlib.Combinatorics.Matroid.Dual
public import Mathlib.Combinatorics.Matroid.Closure
@[expose] public section
noncomputable section
open Set Submodule BigOperators Module LinearMap
namespace DeterminantalKneser
set_option linter.unusedSectionVars false

variable {K E W U U' I : Type*} [Field K] [Fintype E] [DecidableEq E]
variable [AddCommGroup W] [Module K W]
variable [AddCommGroup U] [Module K U] [AddCommGroup U'] [Module K U'] [Fintype I]

theorem linearIndependent_map_basis_iff (b:Basis I K U) (f:U→ₗ[K] U') :
    LinearIndependent K (fun i=>f (b i)) ↔ Function.Injective f := by
  constructor
  · intro h
    rw [←LinearMap.ker_eq_bot]
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hrel : ∑ i:I,b.repr x i • f (b i)=0 := by
      calc
        _ = f (∑ i:I,b.repr x i • b i) := by rw [map_sum]; simp only [map_smul]
        _ = 0 := by rw [b.sum_repr,hx]
    have hc:=Fintype.linearIndependent_iff.mp h (fun i=>b.repr x i) hrel
    rw [←b.sum_repr x]
    simp [hc]
  · intro hinj
    exact b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hinj)

def restrictedCoordinate (v:E→W) (e:E) : Module.Dual K (coeffKernel (K:=K) v) :=
  (LinearMap.proj (R:=K) (φ:=fun _ : E=>K) e).comp (coeffKernel (K:=K) v).subtype

@[simp] theorem restrictedCoordinate_apply (v:E→W) (e:E) (a:coeffKernel (K:=K) v) :
    restrictedCoordinate (K:=K) v e a=a.val e := rfl

theorem restrictedCoordinate_li_iff (v:E→W) (X:Set E) :
    LinearIndepOn K (restrictedCoordinate (K:=K) v) X ↔
      Function.Surjective (kernelProjection (K:=K) v X) := by
  classical
  let : Fintype X := Fintype.ofFinite X
  let b : Basis X K (Module.Dual K (X→K)) := (Pi.basisFun K X).dualBasis
  let f := (kernelProjection (K:=K) v X).dualMap
  have hfun : (fun x:X=>restrictedCoordinate (K:=K) v x.val)=(fun x:X=>f (b x)) := by
    funext x
    ext a
    simp [f,b,Pi.basisFun_repr]
  change LinearIndependent K (fun x:X=>restrictedCoordinate (K:=K) v x.val) ↔ _
  rw [hfun,linearIndependent_map_basis_iff b f]
  exact LinearMap.dualMap_injective_iff

theorem restrictedCoordinate_span (v:E→W) :
    span K (range (restrictedCoordinate (K:=K) v))=⊤ := by
  classical
  let b : Basis E K (Module.Dual K (E→K)) := (Pi.basisFun K E).dualBasis
  let f := ((coeffKernel (K:=K) v).subtype).dualMap
  have hfun : restrictedCoordinate (K:=K) v=(fun e=>f (b e)) := by
    funext e
    ext a
    simp [f,b,Pi.basisFun_repr]
  have hs : Function.Surjective f := LinearMap.dualMap_surjective_of_injective
    (Submodule.injective_subtype _)
  rw [hfun]
  change span K (range (f ∘ b))=⊤
  rw [Set.range_comp,←Submodule.map_span,b.span_eq,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr hs

variable {r:ℕ}

theorem spanning_iff_span_top (M:Matroid E) (v:E→Fin r→K)
    (h:MatrixRepresents M v) (hV:span K (range v)=⊤) (X:Set E) :
    M.Spanning X ↔ span K (v '' X)=⊤ := by
  classical
  have hX : X⊆M.E := by rw [h.1]; exact subset_univ _
  have hr:=matroid_rank M v h hV
  have hx:=rank_eq_span M v h X
  have hrf:M.eRank≠⊤ := (Matroid.eRank_ne_top_iff M).mpr inferInstance
  have hxf:M.eRk X≠⊤ := (M.isRkFinite_set X).eRk_lt_top.ne
  rw [Matroid.spanning_iff_eRk_le hX]
  constructor
  · intro hle
    have hh:=ENat.toNat_le_toNat hle hxf
    rw [hr,hx] at hh
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_fintype_fun_eq_card,Fintype.card_fin]
    exact le_antisymm (by
      have hdim:=Submodule.finrank_le (span K (v '' X))
      simpa using hdim) hh
  · intro ht
    rw [ht,finrank_top,finrank_fintype_fun_eq_card,Fintype.card_fin] at hx
    have he:(M.eRank).toNat=(M.eRk X).toNat := hr.trans hx.symm
    have he' : M.eRank=M.eRk X := by
      rw [←ENat.natCast_toNat_eq_self.mpr hrf,←ENat.natCast_toNat_eq_self.mpr hxf,he]
    exact he'.le

theorem dual_indep_iff_compl_span (M:Matroid E) (v:E→Fin r→K)
    (h:MatrixRepresents M v) (hV:span K (range v)=⊤) (X:Set E) :
    M✶.Indep X ↔ span K (v '' Xᶜ)=⊤ := by
  have hX:X⊆M.E := by rw [h.1];exact subset_univ _
  change M.Coindep X ↔ _
  rw [Matroid.coindep_iff_compl_spanning hX,h.1,←Set.compl_eq_univ_sdiff,
    spanning_iff_span_top M v h hV]

theorem dual_representation (M:Matroid E) (v:E→Fin r→K)
    (h:MatrixRepresents M v) (hV:span K (range v)=⊤) :
    ∃ (s:ℕ) (u:E→Fin s→K), MatrixRepresents M✶ u ∧ span K (range u)=⊤ := by
  classical
  let D := Module.Dual K (coeffKernel (K:=K) v)
  let s := finrank K D
  let b := Module.finBasis K D
  let e : D≃ₗ[K] (Fin s→K) := b.equivFun
  let u:E→Fin s→K := fun a=>e (restrictedCoordinate (K:=K) v a)
  refine ⟨s,u,⟨by rw [Matroid.dual_ground,h.1],?_⟩,?_⟩
  · intro X
    rw [dual_indep_iff_compl_span M v h hV X,←kernelProjection_surj_iff v hV X,
      ←restrictedCoordinate_li_iff v X]
    change LinearIndependent K (fun a:X=>restrictedCoordinate (K:=K) v a.val) ↔
      LinearIndependent K (fun a:X=>e (restrictedCoordinate (K:=K) v a.val))
    exact (e.toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot.mpr e.injective)).symm
  · change span K (range (fun a:E=>e (restrictedCoordinate (K:=K) v a)))=⊤
    change span K (range (e.toLinearMap ∘ restrictedCoordinate (K:=K) v))=⊤
    rw [Set.range_comp,←Submodule.map_span,
      restrictedCoordinate_span,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e.surjective

#print axioms dual_representation
end DeterminantalKneser
