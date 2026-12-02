module
public import CapeShapeRestriction
@[expose] public section
open Finset
namespace CapeZemel
noncomputable section
variable {α:Type*} [DecidableEq α]
set_option linter.unusedSectionVars false

def layerRelabel (S:Finset α) (r:ℕ) (σ:Equiv.Perm α) :
    Layer S r ≃ Layer (S.map σ.toEmbedding) r where
  toFun B:=mkLayer (S:=S.map σ.toEmbedding) (B:=B.val.map σ.toEmbedding) (map_subset_map.mpr (layer_sub B)) (by rw [card_map,layer_card B])
  invFun B:=mkLayer (S:=S) (B:=B.val.map σ.symm.toEmbedding) (by
    intro a ha
    obtain ⟨b,hb,rfl⟩:=mem_map.mp ha
    have h:=layer_sub B hb
    obtain ⟨c,hc,hcb⟩:=mem_map.mp h
    simpa [←hcb] using hc)
    (by rw [card_map,layer_card B])
  left_inv B:=by
    apply Subtype.ext
    change (B.val.map σ.toEmbedding).map σ.symm.toEmbedding=B.val
    ext a
    simp
  right_inv B:=by
    apply Subtype.ext
    change (B.val.map σ.symm.toEmbedding).map σ.toEmbedding=B.val
    ext a
    simp

def relabelFun (S:Finset α) (r:ℕ) (σ:Equiv.Perm α) :
    (Layer S r→ℚ)≃ₗ[ℚ](Layer (S.map σ.toEmbedding) r→ℚ) :=
  LinearEquiv.funCongrLeft ℚ ℚ (layerRelabel S r σ).symm

lemma relabelFun_apply (S:Finset α) (r:ℕ) (σ:Equiv.Perm α)
    (f:Layer S r→ℚ) (B:Layer S r) :
    relabelFun S r σ f (layerRelabel S r σ B)=f B := by
  change f ((layerRelabel S r σ).symm (layerRelabel S r σ B))=f B
  rw [Equiv.symm_apply_apply]

lemma relabel_subset {S:Finset α} {r s:ℕ} (σ:Equiv.Perm α) (A:Layer S r) (B:Layer S s) :
    (layerRelabel S r σ A).val⊆(layerRelabel S s σ B).val ↔ A.val⊆B.val := by
  change A.val.map σ.toEmbedding⊆B.val.map σ.toEmbedding ↔ _
  exact map_subset_map

lemma harmonic_iff_relabel (S:Finset α) (r:ℕ) (σ:Equiv.Perm α) (f:Layer S r→ℚ) :
    relabelFun S r σ f∈Harmonic (S.map σ.toEmbedding) r ↔ f∈Harmonic S r := by
  classical
  by_cases hr:0<r
  · have h (T:Finset α) (g:Layer T r→ℚ) :
        g∈Harmonic T r ↔ ∀ A:Layer T (r-1), (∑ B:Layer T r,if A.val⊆B.val then g B else 0)=0 := by
      rw [Harmonic,LinearMap.mem_ker]
      constructor
      · intro hg A
        simpa only [downMap_apply T r hr,Pi.zero_apply] using congrFun hg A
      · intro hg
        funext A
        rw [downMap_apply T r hr]
        exact hg A
    rw [h,h]
    have hs (A:Layer S (r-1)) :
        (∑ B:Layer (S.map σ.toEmbedding) r,if (layerRelabel S (r-1) σ A).val⊆B.val then relabelFun S r σ f B else 0)=
        ∑ B:Layer S r,if A.val⊆B.val then f B else 0 := by
      rw [←(layerRelabel S r σ).sum_comp]
      apply sum_congr rfl
      intro B _
      simp only [relabel_subset,relabelFun_apply]
    constructor
    · intro hA A
      rw [←hs]
      exact hA (layerRelabel S (r-1) σ A)
    · intro hA A
      obtain ⟨A',rfl⟩:=(layerRelabel S (r-1) σ).surjective A
      rw [hs]
      exact hA A'
  · have he:r=0:=by omega
    subst r
    simp [Harmonic,downMap,LinearMap.ker_zero]

lemma harmonic_map (S:Finset α) (r:ℕ) (σ:Equiv.Perm α) :
    (Harmonic S r).map (relabelFun S r σ).toLinearMap = Harmonic (S.map σ.toEmbedding) r := by
  ext f
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact (harmonic_iff_relabel S r σ g).mpr hg
  · intro hf
    obtain ⟨g,rfl⟩:=(relabelFun S r σ).surjective f
    exact ⟨g,(harmonic_iff_relabel S r σ g).mp hf,rfl⟩

def complementLayer (S:Finset α) (r:ℕ) (hS:S.card=2*r) (B:Layer S r) : Layer S r :=
  mkLayer (B:=S\B.val) sdiff_subset (by rw [card_sdiff_of_subset (layer_sub B),layer_card B,hS]; omega)

lemma complement_invol (S:Finset α) (r:ℕ) (hS:S.card=2*r) (B:Layer S r) :
    complementLayer S r hS (complementLayer S r hS B)=B := by
  apply Subtype.ext
  change S\(S\B.val)=B.val
  ext a
  simp only [mem_sdiff]
  have hsub:=layer_sub B
  by_cases ha:a∈B.val
  · simp [ha,hsub ha]
  · simp [ha]

lemma relabel_complement (S:Finset α) (r:ℕ) (hS:S.card=2*r) (σ:Equiv.Perm α)
    (B:Layer S r) :
    layerRelabel S r σ (complementLayer S r hS B)=
    complementLayer (S.map σ.toEmbedding) r (by rw [card_map,hS]) (layerRelabel S r σ B) := by
  apply Subtype.ext
  change (S\B.val).map σ.toEmbedding=S.map σ.toEmbedding\B.val.map σ.toEmbedding
  exact map_sdiff (f:=σ.toEmbedding) S B.val

def complementEig (S:Finset α) (r:ℕ) (hS:S.card=2*r) :
    Submodule ℚ (Layer S r→ℚ) where
  carrier:={f | ∀ B, f (complementLayer S r hS B)=(-1:ℚ)^r*f B}
  zero_mem':=by intro B; simp
  add_mem':=by
    intro f g hf hg B
    change f (complementLayer S r hS B)+g (complementLayer S r hS B)=(-1:ℚ)^r*(f B+g B)
    rw [hf B,hg B,mul_add]
  smul_mem':=by
    intro c f hf B
    change c*f (complementLayer S r hS B)=(-1:ℚ)^r*(c*f B)
    rw [hf B]
    ring

lemma eig_relabel (S:Finset α) (r:ℕ) (hS:S.card=2*r) (σ:Equiv.Perm α)
    (f:Layer S r→ℚ) :
    f∈complementEig S r hS → relabelFun S r σ f∈complementEig _ r (by rw [card_map,hS]) := by
  intro hf C
  obtain ⟨B,rfl⟩:=(layerRelabel S r σ).surjective C
  rw [←relabel_complement S r hS σ B,relabelFun_apply,relabelFun_apply]
  exact hf B

section
variable [LinearOrder α]
lemma harmonic_in_eig (S:Finset α) (r:ℕ) (hS:S.card=2*r)
    (w:α→ℕ) (hw:StrictMono w) :
    Harmonic S r ≤ complementEig S r hS := by
  classical
  rw [←matchingVec_span S r w hw (by omega)]
  apply Submodule.span_le.mpr
  rintro _ ⟨M,rfl⟩
  intro B
  have hwhole:M.val.lefts∪M.val.rights=S:=by
    apply eq_of_subset_of_card_le (union_subset M.val.lefts_sub M.val.rights_sub)
    rw [card_union_of_disjoint M.val.lefts_disjoint_rights,M.val.lefts_card,M.val.rights_card,M.property,hS]
    omega
  by_cases hB:M.val.selected B.val
  · have hs:=M.val.selected_complement B.val hB
    rw [hwhole] at hs
    unfold matchingVec BracketMatching.harmonicVec
    rw [ite_eq_left hB,ite_eq_left (show M.val.selected (complementLayer S r hS B).val from hs)]
    have he:=M.val.selected_complement_sign B.val hB
    rw [hwhole,M.property] at he
    exact he
  · have hc:¬M.val.selected (complementLayer S r hS B).val:=by
      intro hh
      have h:=M.val.selected_complement _ hh
      rw [hwhole] at h
      change M.val.selected (complementLayer S r hS (complementLayer S r hS B)).val at h
      rw [complement_invol] at h
      exact hB h
    unfold matchingVec BracketMatching.harmonicVec
    rw [ite_eq_right hB,ite_eq_right hc,mul_zero]
end

lemma codim_mono_relabel (S:Finset α) (r:ℕ) (σ:Equiv.Perm α)
    (U:Submodule ℚ (Layer S r→ℚ)) (V:Submodule ℚ (Layer (S.map σ.toEmbedding) r→ℚ))
    (h:U.map (relabelFun S r σ).toLinearMap≤V) :
    Module.finrank ℚ U-Module.finrank ℚ ↥(Harmonic S r⊓U) ≤
    Module.finrank ℚ V-Module.finrank ℚ ↥(Harmonic (S.map σ.toEmbedding) r⊓V) := by
  let e:=relabelFun S r σ
  have hm:(Harmonic S r⊔U).map e.toLinearMap≤Harmonic (S.map σ.toEmbedding) r⊔V:=by
    rw [Submodule.map_sup,harmonic_map]
    exact sup_le_sup le_rfl h
  have hdim:=Submodule.finrank_mono hm
  have hEq (Z:Submodule ℚ (Layer S r→ℚ)) :
      Module.finrank ℚ ↥(Z.map e.toLinearMap)=Module.finrank ℚ Z :=
    (LinearEquiv.finrank_eq (e.submoduleMap Z)).symm
  rw [hEq] at hdim
  have hK:=hEq (Harmonic S r)
  rw [harmonic_map] at hK
  have h1:=Submodule.finrank_sup_add_finrank_inf_eq (Harmonic S r) U
  have h2:=Submodule.finrank_sup_add_finrank_inf_eq (Harmonic (S.map σ.toEmbedding) r) V
  have h3:=Submodule.finrank_mono (show Harmonic S r⊓U≤U from inf_le_right)
  have h4:=Submodule.finrank_mono (show Harmonic (S.map σ.toEmbedding) r⊓V≤V from inf_le_right)
  omega

#print axioms codim_mono_relabel
#print axioms harmonic_in_eig
end
end CapeZemel
