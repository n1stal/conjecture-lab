module
public import QuantumCompression

@[expose] public section
namespace QuantumCover
noncomputable section
open Finset
open LinearMap
set_option linter.unusedSectionVars false
variable {d:ℕ}

theorem vec_add_self (x:Vec (Site d)) : x+x=0 := by
  ext v
  exact zmod2_add_self _

theorem add_eq_zero_iff (a b:K) : a+b=0 ↔ a=b := by
  constructor
  · intro h
    calc
      a = a+(b+b) := by rw [zmod2_add_self,add_zero]
      _ = b := by rw [←add_assoc,h,zero_add]
  · intro h
    rw [h,zmod2_add_self]

theorem vec_add_eq_zero_iff (a b:Vec (Site d)) : a+b=0 ↔ a=b := by
  constructor
  · intro h
    ext v
    exact (add_eq_zero_iff _ _).mp (congrFun h v)
  · intro h
    rw [h,vec_add_self]

theorem mask_add_cross (i j:Fin 3) (hij:i≠j) (x:Vec (Site d)) :
    blockMask d j (x+blockMask d i x)=blockMask d j x := by
  rw [map_add,blockMask_eq_zero hij (blockMask_mem i x),add_zero]

theorem erase_eq_pair (i j k:Fin 3) (hij:i≠j) (hik:i≠k) (hjk:j≠k) (x:Vec (Site d)) :
    x+blockMask d k x=blockMask d i x+blockMask d j x := by
  ext v
  have hv : v.1=i ∨ v.1=j ∨ v.1=k := by omega
  rcases hv with h|h|h
  · simp [Pi.add_apply,blockMask_apply,h,hik,hij]
  · simp [Pi.add_apply,blockMask_apply,h,hjk,Ne.symm hij]
  · simp [Pi.add_apply,blockMask_apply,h,Ne.symm hik,Ne.symm hjk,zmod2_add_self]

def typeClass (m:Setting (Site d)) (j:Fin 3) : Finset (Site d) :=
  univ.filter (fun v=>m v=j)

@[simp] theorem mem_typeClass (m:Setting (Site d)) (j:Fin 3) (v:Site d) :
    v∈typeClass m j ↔ m v=j := by simp [typeClass]

def remainderMap (O:DotIso (Site d)) (i:Fin 3) :
    Vec (Site d) →ₗ[K] Vec (Site d) :=
  O.val.toLinearMap.comp (LinearMap.id+blockMask d i)

theorem remainder_apply (O:DotIso (Site d)) (i:Fin 3) (x:Vec (Site d)) :
    remainderMap O i x=O.val (x+blockMask d i x) := rfl

theorem project_remainder (O:DotIso (Site d)) (i j:Fin 3) (hij:i≠j) (x:Vec (Site d)) :
    projectBlock O j (remainderMap O i x)=O.val (blockMask d j x) := by
  rw [projectBlock_apply,remainder_apply,LinearEquiv.symm_apply_apply,mask_add_cross i j hij]

theorem rem_plus_block (O:DotIso (Site d)) (i:Fin 3) (x:Vec (Site d)) :
    remainderMap O i x+O.val (blockMask d i x)=O.val x := by
  rw [remainder_apply,←map_add,add_assoc,vec_add_self,add_zero]

theorem compat_iff (O:DotIso (Site d)) (m:Setting (Site d)) (i j:Fin 3)
    (hij:i≠j) (x:Vec (Site d)) :
    x∈test O m ↔
      remainderMap O i x∈supportSpace (changed m i) ∧
      restrictLin (changed m i) (O.val (blockMask d i x)) =
        restrictLin (changed m i) (projectBlock O j (remainderMap O i x)+
          maskLin (typeClass m j) (remainderMap O i x)) := by
  rw [mem_test,mem_supportSpace]
  let u:=remainderMap O i x
  let b:=O.val (blockMask d i x)
  let p:=projectBlock O j u
  have hp:p=O.val (blockMask d j x):=project_remainder O i j hij x
  have hsum:u+b=O.val x:=rem_plus_block O i x
  constructor
  · intro hx
    refine ⟨?_,?_⟩
    · intro v hv
      have hh:m v=i:=by simpa using hv
      have hz:=hx v
      rw [hh,←remainder_apply] at hz
      exact hz
    · change restrictLin (changed m i) b=restrictLin (changed m i) (p+maskLin _ u)
      ext v
      have hvi:m v.val≠i:=(mem_changed _ _ _).mp v.property
      by_cases hvj:m v.val=j
      · have hz:=hx v.val
        rw [hvj,map_add,←hp,←hsum] at hz
        have hz':(u v.val+b v.val)+p v.val=0:=hz
        change b v.val=(p+maskLin (typeClass m j) u) v.val
        rw [Pi.add_apply,mask_apply,ite_eq_left (by simpa using hvj)]
        have hh := (add_eq_zero_iff _ _).mp hz'
        calc
          b v.val = (b v.val+u v.val)+u v.val:=by rw [add_assoc,zmod2_add_self,add_zero]
          _ = p v.val+u v.val := by rw [add_comm (b v.val) (u v.val),hh]
      · have hh:=erase_eq_pair i j (m v.val) hij (Ne.symm hvi) (Ne.symm hvj) x
        have hz:=hx v.val
        rw [hh,map_add,←hp] at hz
        have hz':b v.val+p v.val=0:=hz
        change b v.val=(p+maskLin (typeClass m j) u) v.val
        rw [Pi.add_apply,mask_apply,ite_eq_right (by simpa using hvj),add_zero]
        exact (add_eq_zero_iff _ _).mp hz'
  · rintro ⟨hs,hrest⟩ v
    by_cases hvi:m v=i
    · rw [hvi,←remainder_apply]
      exact hs v (by simp [hvi])
    · have hh:=congrFun hrest ⟨v,(mem_changed _ _ _).mpr hvi⟩
      change b v=(p+maskLin (typeClass m j) u) v at hh
      by_cases hvj:m v=j
      · rw [Pi.add_apply,mask_apply,ite_eq_left (by simpa using hvj)] at hh
        rw [hvj,map_add,←hp,←hsum,Pi.add_apply,Pi.add_apply,hh]
        rw [add_comm (p v) (u v),←add_assoc,zmod2_add_self (u v),zero_add,zmod2_add_self]
      · rw [Pi.add_apply,mask_apply,ite_eq_right (by simpa using hvj),add_zero] at hh
        rw [erase_eq_pair i j (m v) hij (Ne.symm hvi) (Ne.symm hvj),map_add,←hp,Pi.add_apply]
        change b v+p v=0
        rw [hh,zmod2_add_self]

theorem rem_mem_comp (O:DotIso (Site d)) (m:Setting (Site d)) (i:Fin 3)
    (x:test O m) : remainderMap O i x.val∈compSpace O i (changed m i) := by
  refine ⟨?_,?_⟩
  · apply (mem_supportSpace _ _).mpr
    intro v hv
    have hh:m v=i:=by simpa using hv
    have hz:=(mem_test _ _ _).mp x.property v
    rw [hh,←remainder_apply] at hz
    exact hz
  · apply (orthogonal_image_iff O i _).mpr
    rw [remainder_apply,LinearEquiv.symm_apply_apply,blockMask_add_erase]

def rem (O:DotIso (Site d)) (m:Setting (Site d)) (i:Fin 3) :
    test O m →ₗ[K] compSpace O i (changed m i) :=
  LinearMap.codRestrict _ ((remainderMap O i).domRestrict (test O m)) (rem_mem_comp O m i)

theorem rem_val (O:DotIso (Site d)) (m:Setting (Site d)) (i:Fin 3) (x:test O m) :
    (rem O m i x : Vec (Site d))=remainderMap O i x.val := rfl

def restrictionBlockMap (O:DotIso (Site d)) (i:Fin 3) (T:Finset (Site d)) :
    blockSpace d i →ₗ[K] Vec T :=
  (restrictLin T).comp (O.val.toLinearMap.comp (blockSpace d i).subtype)

theorem restrictionBlockMap_range (O:DotIso (Site d)) (i:Fin 3) (T:Finset (Site d)) :
    LinearMap.range (restrictionBlockMap O i T)=restrictedBlock O i T := by
  rw [restrictionBlockMap,LinearMap.range_comp,LinearMap.range_comp,Submodule.range_subtype,restrictedBlock,imageBlock]

theorem rem_ker_dim (O:DotIso (Site d)) (m:Setting (Site d)) (i:Fin 3) :
    Module.finrank K (LinearMap.ker (rem O m i))+projRank O i (changed m i)=d := by
  let f:=restrictionBlockMap O i (changed m i)
  let A:=LinearMap.ker (rem O m i)
  let B:=LinearMap.ker f
  have hmaps : A.map (test O m).subtype=B.map (blockSpace d i).subtype := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩:=Submodule.mem_map.mp hx
      have hz : remainderMap O i y.val=0 := by
        have hh:=congrArg Subtype.val (LinearMap.mem_ker.mp hy)
        exact hh
      have h : y.val+blockMask d i y.val=0 := O.val.injective (by simpa [remainder_apply] using hz)
      have he: y.val=blockMask d i y.val := (vec_add_eq_zero_iff _ _).mp h
      have hb:y.val∈blockSpace d i:=by rw [he];exact blockMask_mem i _
      refine Submodule.mem_map.mpr ⟨⟨y.val,hb⟩,?_,rfl⟩
      apply LinearMap.mem_ker.mpr
      ext v
      have hv : m v.val≠i :=(mem_changed _ _ _).mp v.property
      have hh:=(mem_test _ _ _).mp y.property v.val
      rw [blockMask_eq_zero (Ne.symm hv) hb,add_zero] at hh
      exact hh
    · intro hx
      obtain ⟨y,hy,rfl⟩:=Submodule.mem_map.mp hx
      have hz : ∀ v∈changed m i,O.val y.val v=0 := by
        intro v hv
        exact congrFun (LinearMap.mem_ker.mp hy) ⟨v,hv⟩
      have ht : y.val∈test O m:=test_of_block_zeros O m i y.val y.property hz
      refine Submodule.mem_map.mpr ⟨⟨y.val,ht⟩,?_,rfl⟩
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      change remainderMap O i y.val=0
      rw [remainder_apply,blockMask_eq_self y.property,vec_add_self,map_zero]
  have hdim:=congrArg (fun W:Submodule K (Vec (Site d))=>Module.finrank K W) hmaps
  rw [Submodule.finrank_map_subtype_eq,Submodule.finrank_map_subtype_eq] at hdim
  change Module.finrank K (LinearMap.ker (rem O m i))=Module.finrank K B at hdim
  have hr:=LinearMap.finrank_range_add_finrank_ker f
  rw [block_finrank] at hr
  change Module.finrank K (LinearMap.range (restrictionBlockMap O i (changed m i)))+
    Module.finrank K B=d at hr
  rw [restrictionBlockMap_range,←projRank] at hr
  omega

theorem orthogonal_restrict_iff (O:DotIso (Site d)) (i:Fin 3) (T:Finset (Site d))
    (w:Vec (Site d)) :
    restrictLin T w∈restrictedBlock O i T ↔
      ∀ v∈compSpace O i T,dotForm w v=0 := by
  constructor
  · intro hw v hv
    obtain ⟨b,hb,hb'⟩:=Submodule.mem_map.mp hw
    have hd : dotForm b v=0 := hv.2 b hb
    rw [←extend_restrict_of_support T v hv.1,dot_restrict_extend]
    rw [←extend_restrict_of_support T v hv.1,dot_restrict_extend,hb'] at hd
    exact hd
  · intro h
    have ho : restrictLin T w∈dotForm.orthogonal (dotForm.orthogonal (restrictedBlock O i T)) := by
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro v hv
      have hmem : extendLin T v∈compSpace O i T := by
        rw [compSpace_map]
        exact Submodule.mem_map.mpr ⟨v,hv,rfl⟩
      have hz:=h (extendLin T v) hmem
      rw [dot_restrict_extend] at hz
      rw [dot_symm]
      exact hz
    rwa [LinearMap.BilinForm.orthogonal_orthogonal dot_nondegenerate dot_refl] at ho

theorem remainder_reconstruct (O:DotIso (Site d)) (i:Fin 3) (T:Finset (Site d))
    (u:compSpace O i T) (b:blockSpace d i) :
    blockMask d i (b.val+O.val.symm u.val)=b.val ∧
    remainderMap O i (b.val+O.val.symm u.val)=u.val := by
  have horth:= (orthogonal_image_iff O i u.val).mp u.property.2
  have hmask : blockMask d i (b.val+O.val.symm u.val)=b.val := by
    rw [map_add,blockMask_eq_self b.property,horth,add_zero]
  refine ⟨hmask,?_⟩
  rw [remainder_apply,hmask,add_comm (b.val) (O.val.symm u.val),add_assoc,vec_add_self,add_zero,
    LinearEquiv.apply_symm_apply]

theorem rem_range_eq (O:DotIso (Site d)) (m:Setting (Site d)) (i j:Fin 3) (hij:i≠j) :
    LinearMap.range (rem O m i)=LinearMap.ker
      (compression O i j (changed m i) (typeClass m j)) := by
  ext u
  constructor
  · rintro ⟨x,rfl⟩
    apply LinearMap.mem_ker.mpr
    ext v
    have hcomp:= (compat_iff O m i j hij x.val).mp x.property
    have hblock : O.val (blockMask d i x.val)∈imageBlock O i :=
      Submodule.mem_map.mpr ⟨_,blockMask_mem i _,rfl⟩
    have hproj : restrictLin (changed m i)
        (projectBlock O j (remainderMap O i x.val)+maskLin (typeClass m j) (remainderMap O i x.val))
          ∈restrictedBlock O i (changed m i) :=
      Submodule.mem_map.mpr ⟨_,hblock,hcomp.2⟩
    have hd := (orthogonal_restrict_iff O i (changed m i) _).mp hproj v.val v.property
    rw [compression_apply,rem_val]
    rw [LinearMap.BilinForm.add_left] at hd
    exact hd
  · intro hu
    let w:=projectBlock O j u.val+maskLin (typeClass m j) u.val
    have hr : restrictLin (changed m i) w∈restrictedBlock O i (changed m i) := by
      apply (orthogonal_restrict_iff O i (changed m i) w).mpr
      intro v hv
      have hz0 : compression O i j (changed m i) (typeClass m j) u=0 := LinearMap.mem_ker.mp hu
      have hz : compression O i j (changed m i) (typeClass m j) u ⟨v,hv⟩=0 :=
        DFunLike.congr_fun hz0 (⟨v,hv⟩:compSpace O i (changed m i))
      rw [compression_apply] at hz
      simpa [w,LinearMap.BilinForm.add_left] using hz
    obtain ⟨b,hb,hrestrict⟩:=Submodule.mem_map.mp hr
    obtain ⟨b',hb',heq⟩:=Submodule.mem_map.mp hb
    have heq' : O.val b'=b := heq
    let bb:blockSpace d i:=⟨b',hb'⟩
    let x:=bb.val+O.val.symm u.val
    have hrec:=remainder_reconstruct O i (changed m i) u bb
    have hx:x∈test O m := by
      apply (compat_iff O m i j hij x).mpr
      change remainderMap O i (bb.val+O.val.symm u.val)∈supportSpace (changed m i) ∧
        restrictLin (changed m i) (O.val (blockMask d i (bb.val+O.val.symm u.val))) =
          restrictLin (changed m i) (projectBlock O j (remainderMap O i (bb.val+O.val.symm u.val))+
            maskLin (typeClass m j) (remainderMap O i (bb.val+O.val.symm u.val)))
      rw [hrec.1,hrec.2]
      refine ⟨u.property.1,?_⟩
      change restrictLin (changed m i) (O.val b')=restrictLin (changed m i) w
      rw [heq']
      exact hrestrict
    refine ⟨⟨x,hx⟩,?_⟩
    apply Subtype.ext
    exact hrec.2

/-- Exact natural-number version of dim(W)=d+t−2r−rank(B). -/
theorem exact_dimension (O:DotIso (Site d)) (m:Setting (Site d)) (i j:Fin 3) (hij:i≠j) :
    Module.finrank K (test O m)+2*projRank O i (changed m i)+
      compRank O i j (changed m i) (typeClass m j)= d+(changed m i).card := by
  have h1:=LinearMap.finrank_range_add_finrank_ker (rem O m i)
  have h2:=rem_ker_dim O m i
  have h3:=LinearMap.finrank_range_add_finrank_ker
    (compression O i j (changed m i) (typeClass m j))
  rw [rem_range_eq O m i j hij] at h1
  rw [compSpace_dim] at h3
  have hr:=projRank_le_size O i (changed m i)
  unfold compRank
  omega

#print axioms exact_dimension
end
end QuantumCover
