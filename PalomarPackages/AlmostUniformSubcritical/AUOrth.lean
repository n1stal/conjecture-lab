module
public import AUModel
public import BlockSpecialization
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Dual.Lemmas
@[expose] public section
namespace PureMulti
open Matrix Module Submodule Set
noncomputable section
universe u v
variable {F:Type u} {K:Type v} [hFieldF:Field F] [hFieldK:Field K] {n:ℕ}

def auDotOrth (U:Submodule F (Fin n→F)):Submodule F (Fin n→F) :=
  U.dualAnnihilator.comap (dotProductEquiv F (Fin n)).toLinearMap

theorem mem_auDotOrth {U:Submodule F (Fin n→F)} {x:Fin n→F} :
    x∈auDotOrth U ↔ ∀u∈U,u⬝ᵥx=0 := by
  change (dotProductEquiv F (Fin n) x)∈U.dualAnnihilator ↔ _
  rw [Submodule.mem_dualAnnihilator]
  simp only [dotProductEquiv_apply_apply,dotProduct_comm x]

theorem auDotOrth_dim (U:Submodule F (Fin n→F)) :
    finrank F (auDotOrth U)+finrank F U=n := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have he := LinearEquiv.finrank_eq (LinearEquiv.ofSubmodule' (dotProductEquiv F (Fin n)) U.dualAnnihilator)
  change finrank F (auDotOrth U)=finrank F U.dualAnnihilator at he
  rw [finrank_fintype_fun_eq_card,Fintype.card_fin] at h
  omega

theorem auDotOrth_anti {U V:Submodule F (Fin n→F)} (h:U≤V) :
    auDotOrth V≤auDotOrth U := by
  intro x hx
  apply mem_auDotOrth.mpr
  intro u hu
  exact mem_auDotOrth.mp hx u (h hu)

theorem auDotOrth_invol (U:Submodule F (Fin n→F)) :
    auDotOrth (auDotOrth U)=U := by
  have h : U≤auDotOrth (auDotOrth U) := by
    intro x hx
    apply mem_auDotOrth.mpr
    intro u hu
    rw [dotProduct_comm]
    exact mem_auDotOrth.mp hu x hx
  have h₁:=auDotOrth_dim U
  have h₂:=auDotOrth_dim (auDotOrth U)
  exact (Submodule.eq_of_le_of_finrank_le h (by omega)).symm

theorem auDotOrth_sup (U V:Submodule F (Fin n→F)) :
    auDotOrth (U⊔V)=auDotOrth U⊓auDotOrth V := by
  unfold auDotOrth
  rw [Submodule.dualAnnihilator_sup_eq,Submodule.comap_inf]

def auBaseSpan (f:F→+*K) (U:Submodule F (Fin n→F)) : Submodule K (Fin n→K) :=
  span K ((fun u:Fin n→F=>f∘u) '' (U:Set (Fin n→F)))

theorem auBaseSpan_range (f:F→+*K) (U:Submodule F (Fin n→F)) {J:Type*} [Fintype J]
    (Y:Matrix (Fin n) J F) (hY:LinearMap.range Y.mulVecLin=U) :
    auBaseSpan f U=LinearMap.range (Y.map f).mulVecLin := by
  rw [auBaseSpan,Matrix.range_mulVecLin]
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨c,hc⟩ := (hY.symm ▸ hu : u∈LinearMap.range Y.mulVecLin)
    have he:f∘u=(Y.map f)*ᵥ(f∘c):=by
      rw [←hc]
      funext i
      exact RingHom.map_mulVec f Y c i
    change (f∘u) ∈ span K (Set.range (Y.map f).col)
    rw [he,←Matrix.range_mulVecLin]
    exact LinearMap.mem_range_self _ _
  · apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    have hj:Y.col j∈U:=by rw [←hY,Matrix.range_mulVecLin]; exact subset_span ⟨j,rfl⟩
    exact subset_span ⟨Y.col j,hj,rfl⟩

theorem auBaseSpan_dim (f:F→+*K) (U:Submodule F (Fin n→F)) :
    finrank K (auBaseSpan f U)=finrank F U := by
  obtain ⟨Y,hY⟩:=FulcherCoordinate.padded_matrix U
  rw [auBaseSpan_range f U Y hY]
  change (Y.map f).rank=_
  rw [generic_rank_map]
  change finrank F (LinearMap.range Y.mulVecLin)=_
  rw [hY]

theorem auBaseSpan_orth (f:F→+*K) (U:Submodule F (Fin n→F)) :
    auBaseSpan f (auDotOrth U)=auDotOrth (auBaseSpan f U) := by
  have hle:auBaseSpan f (auDotOrth U)≤auDotOrth (auBaseSpan f U):=by
    apply span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    apply mem_auDotOrth.mpr
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨u,hu,rfl⟩:=hw
      have h:= mem_auDotOrth.mp hv u hu
      change (∑i:Fin n,u i*v i)=0 at h
      change (∑i:Fin n,f (u i)*f (v i))=0
      simp only [←map_mul,←map_sum,h,map_zero]
    | zero => simp
    | add x y _ _ hx hy => rw [add_dotProduct,hx,hy,add_zero]
    | smul a x _ hx => rw [smul_dotProduct,hx,smul_zero]
  have h₁:=auDotOrth_dim U
  have h₂:=auDotOrth_dim (auBaseSpan f U)
  rw [auBaseSpan_dim] at h₂
  exact Submodule.eq_of_le_of_finrank_le hle (by rw [auBaseSpan_dim]; omega)

def auVectorRank (f:F→+*K) (C:Submodule K (Fin n→K)) (U:Submodule F (Fin n→F)):ℕ :=
  finrank K C-finrank K ↥(C⊓auDotOrth (auBaseSpan f U))

theorem auVectorRank_dual (f:F→+*K) (C:Submodule K (Fin n→K)) (U:Submodule F (Fin n→F)) :
    (auVectorRank f (auDotOrth C) U:ℤ) =
      (finrank F U:ℤ)-(finrank K C:ℤ)+auVectorRank f C (auDotOrth U) := by
  unfold auVectorRank
  rw [auBaseSpan_orth,auDotOrth_invol,←auDotOrth_sup]
  have h₁:=auDotOrth_dim C
  have h₂:=auDotOrth_dim (C⊔auBaseSpan f U)
  have hd:=Submodule.finrank_sup_add_finrank_inf_eq C (auBaseSpan f U)
  rw [auBaseSpan_dim] at hd
  have hi:=Submodule.finrank_mono (show C⊓auBaseSpan f U≤C from inf_le_left)
  have hle:=Submodule.finrank_mono (auDotOrth_anti (show C≤C⊔auBaseSpan f U from le_sup_left))
  omega

#print axioms auVectorRank_dual
end
end PureMulti
