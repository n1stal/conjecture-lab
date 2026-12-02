module
public import QuantumStructure

@[expose] public section
namespace QuantumCover
noncomputable section
open Finset
open LinearMap
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem dot_refl : (dotForm (V:=V)).IsRefl := by
  intro x y h
  rw [dot_symm]
  exact h

theorem dot_restrict_extend (S:Finset V) (y:Vec V) (x:Vec S) :
    dotForm y (extendLin S x) = dotForm (restrictLin S y) x := by
  rw [dot_apply,dot_apply]
  calc
    _ = ∑ v∈S,y v*(extendLin S x) v := by
      symm
      apply sum_subset (subset_univ S)
      intro v _ hv
      simp [extendLin,hv]
    _ = ∑ v:↥S,y v.val*(extendLin S x) v.val := by
      exact Finset.sum_subtype S (fun _=>Iff.rfl) _
    _ = _ := by
      apply sum_congr rfl
      intro v _
      simp [extendLin,restrictLin,v.property]

theorem extend_restrict_of_support (S:Finset V) (x:Vec V) (hx:x∈supportSpace S) :
    extendLin S (restrictLin S x)=x := by
  ext v
  by_cases hv:v∈S
  · simp [extendLin,restrictLin,hv]
  · simp [extendLin,hv,(mem_supportSpace _ _).mp hx v hv]

theorem restrict_extend (S:Finset V) (x:Vec S) :
    restrictLin S (extendLin S x)=x := by
  ext v
  simp [extendLin,restrictLin,v.property]

theorem dot_mask_left (S:Finset V) (x y:Vec V) :
    dotForm (maskLin S x) y=dotForm x (maskLin S y) := by
  simp only [dot_apply]
  apply sum_congr rfl
  intro v _
  by_cases hv:v∈S <;> simp [mask_apply,hv]

variable {d:ℕ}
def imageBlock (O:DotIso (Site d)) (i:Fin 3) : Submodule K (Vec (Site d)) :=
  (blockSpace d i).map O.val.toLinearMap

theorem imageBlock_finrank (O:DotIso (Site d)) (i:Fin 3) :
    Module.finrank K (imageBlock O i)=d := by
  rw [imageBlock,O.val.finrank_map_eq,block_finrank]

def projectBlock (O:DotIso (Site d)) (i:Fin 3) :
    Vec (Site d) →ₗ[K] Vec (Site d) :=
  O.val.toLinearMap.comp ((blockMask d i).comp O.val.symm.toLinearMap)

theorem projectBlock_apply (O:DotIso (Site d)) (i:Fin 3) (u:Vec (Site d)) :
    projectBlock O i u = O.val (blockMask d i (O.val.symm u)) := rfl

theorem blockMask_mem (i:Fin 3) (x:Vec (Site d)) :
    blockMask d i x∈blockSpace d i := by
  apply (mem_supportSpace _ _).mpr
  intro v hv
  have h:v.1≠i:=by simpa using hv
  simp [blockMask_apply,h]

theorem blockMask_idem (i:Fin 3) (x:Vec (Site d)) :
    blockMask d i (blockMask d i x)=blockMask d i x :=
  blockMask_eq_self (blockMask_mem i x)

theorem blockMask_add_erase (i:Fin 3) (x:Vec (Site d)) :
    blockMask d i (x+blockMask d i x)=0 := by
  ext v
  by_cases hv:v.1=i
  · simp [blockMask_apply,hv,zmod2_add_self]
  · simp [blockMask_apply,hv]

theorem orthogonal_image_iff (O:DotIso (Site d)) (i:Fin 3) (u:Vec (Site d)) :
    u∈dotForm.orthogonal (imageBlock O i) ↔ blockMask d i (O.val.symm u)=0 := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h
    ext v
    by_cases hv:v.1=i
    · let e:Vec (Site d):=Pi.single v 1
      have he:e∈blockSpace d i:=by
        apply (mem_supportSpace _ _).mpr
        intro w hw
        have hw':w.1≠i:=by simpa using hw
        have hne:w≠v:=by intro he;subst w;exact hw' hv
        simp [e,hne]
      have hm : O.val e∈imageBlock O i:=Submodule.mem_map.mpr ⟨e,he,rfl⟩
      have hd:=h (O.val e) hm
      have hdot : dotForm e (O.val.symm u)=0 := by
        rw [←O.property e (O.val.symm u),LinearEquiv.apply_symm_apply]
        exact hd
      have hu : O.val.symm u v=0 := by simpa [e,Pi.single_apply,ite_mul] using hdot
      simp [blockMask_apply,hv,hu]
    · simp [blockMask_apply,hv]
  · intro h y hy
    obtain ⟨x,hx,rfl⟩:=Submodule.mem_map.mp hy
    have hzero : dotForm x (O.val.symm u)=0 := by
      rw [←blockMask_eq_self hx,blockMask,dot_mask_left]
      change dotForm x (blockMask d i (O.val.symm u))=0
      rw [h]
      simp
    change dotForm (O.val x) u=0
    rw [←O.val.apply_symm_apply u,O.property]
    exact hzero

def restrictedBlock (O:DotIso (Site d)) (i:Fin 3) (T:Finset (Site d)) :
    Submodule K (Vec T) :=
  (imageBlock O i).map (restrictLin T)

def projRank (O:DotIso (Site d)) (i:Fin 3) (T:Finset (Site d)) : ℕ :=
  Module.finrank K (restrictedBlock O i T)

def compSpace (O:DotIso (Site d)) (i:Fin 3) (T:Finset (Site d)) :
    Submodule K (Vec (Site d)) := supportSpace T ⊓ dotForm.orthogonal (imageBlock O i)

theorem compSpace_map (O:DotIso (Site d)) (i:Fin 3) (T:Finset (Site d)) :
    compSpace O i T = (dotForm.orthogonal (restrictedBlock O i T)).map (extendLin T) := by
  ext u
  constructor
  · intro hu
    refine Submodule.mem_map.mpr ⟨restrictLin T u,?_,extend_restrict_of_support T u hu.1⟩
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro x hx
    obtain ⟨y,hy,rfl⟩:=Submodule.mem_map.mp hx
    rw [←dot_restrict_extend,extend_restrict_of_support T u hu.1]
    exact hu.2 y hy
  · intro hu
    obtain ⟨x,hx,rfl⟩:=Submodule.mem_map.mp hu
    refine ⟨⟨x,rfl⟩,?_⟩
    change extendLin T x∈dotForm.orthogonal (imageBlock O i)
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro y hy
    rw [dot_restrict_extend]
    exact hx (restrictLin T y) (Submodule.mem_map.mpr ⟨y,hy,rfl⟩)

theorem compSpace_dim (O:DotIso (Site d)) (i:Fin 3) (T:Finset (Site d)) :
    Module.finrank K (compSpace O i T)=T.card-projRank O i T := by
  rw [compSpace_map,←(Submodule.equivMapOfInjective (extendLin T) (extend_injective T) _).finrank_eq,
      LinearMap.BilinForm.finrank_orthogonal dot_nondegenerate]
  simp [projRank]

theorem projRank_le_size (O:DotIso (Site d)) (i:Fin 3) (T:Finset (Site d)) :
    projRank O i T ≤ T.card := by
  unfold projRank
  simpa using (Submodule.finrank_le (restrictedBlock O i T))

def compression (O:DotIso (Site d)) (i j:Fin 3) (T S:Finset (Site d)) :
    LinearMap.BilinForm K (compSpace O i T) :=
  dotForm.comp ((projectBlock O j+maskLin S).comp (compSpace O i T).subtype)
    (compSpace O i T).subtype

theorem compression_apply (O:DotIso (Site d)) (i j:Fin 3) (T S:Finset (Site d))
    (u v:compSpace O i T) :
    compression O i j T S u v =
      dotForm (projectBlock O j (u:Vec (Site d))) (v:Vec (Site d)) +
      dotForm (maskLin S (u:Vec (Site d))) (v:Vec (Site d)) := by
  simp [compression,LinearMap.BilinForm.comp_apply]

def compRank (O:DotIso (Site d)) (i j:Fin 3) (T S:Finset (Site d)) : ℕ :=
  Module.finrank K (LinearMap.range (compression O i j T S))

end
end QuantumCover
