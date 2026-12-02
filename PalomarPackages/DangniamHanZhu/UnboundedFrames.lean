module
public import UnboundedGeometry
public import UnboundedSmallGram

@[expose] public section
namespace QuantumCover
noncomputable section
open Finset LinearMap
set_option linter.unusedSectionVars false
variable {d a l:ℕ}

abbrev OrthBlock (i:Fin 3) := dotForm.orthogonal (blockSpace d i)
def fixedSpace (C:Submodule K (Vec (Site d))) (T:Finset (Site d)) :=
  supportSpace T⊓dotForm.orthogonal C

theorem orth_mask_zero (i:Fin 3) {x:Vec (Site d)} (hx:x∈OrthBlock i) :
    blockMask d i x=0 := by
  ext v
  by_cases hv:v.1=i
  · let u:Vec (Site d):=Pi.single v 1
    have hu:u∈blockSpace d i:=by
      apply (mem_supportSpace _ _).mpr
      intro w hw
      have hne:w≠v:=by intro he;subst w;exact hw (by simpa using hv)
      simp [u,hne]
    have hd:=hx u hu
    have hz:x v=0:=by simpa [dot_apply,u,Pi.single_apply,ite_mul] using hd
    simp [blockMask_apply,hv,hz]
  · simp [blockMask_apply,hv]

theorem block_mem_orth (i j:Fin 3) (hij:i≠j) (x:Vec (Site d)) :
    blockMask d j x∈OrthBlock i:=by
  intro y hy
  rw [dot_symm,dot_blockMask]
  have h:readBlock y j=0:=by
    ext v
    exact (mem_supportSpace _ _).mp hy _ (by simpa using hij.symm)
  simp [h]

def orthMask (i j:Fin 3) (hij:i≠j) : OrthBlock (d:=d) i→ₗ[K] OrthBlock (d:=d) i :=
  ((blockMask d j).domRestrict (OrthBlock i)).codRestrict _ (fun x=>block_mem_orth i j hij x.val)

def invFrame (i:Fin 3) (C:Submodule K (Vec (Site d))) (T:Finset (Site d))
    (u:Fin a→fixedSpace C T) (O:DotIso (Site d)) (hC:imageBlock O i=C) :
    Fin a→OrthBlock (d:=d) i :=
  fun t=>⟨O.val.symm (u t).val,(inv_mem_orth_iff O i (u t).val).mpr (hC ▸ (u t).property.2)⟩

theorem invFrame_independent (i:Fin 3) (C:Submodule K (Vec (Site d))) (T:Finset (Site d))
    (u:Fin a→fixedSpace C T) (hu:LinearIndependent K u) (O:DotIso (Site d)) (hC:imageBlock O i=C) :
    LinearIndependent K (invFrame i C T u O hC) := by
  apply LinearIndependent.of_comp (OrthBlock (d:=d) i).subtype
  exact (hu.map' (fixedSpace C T).subtype (LinearMap.ker_eq_bot_of_injective Subtype.val_injective)).map'
    O.val.symm.toLinearMap (LinearMap.ker_eq_bot_of_injective O.val.symm.injective)

theorem invFrame_mem (i:Fin 3) (C:Submodule K (Vec (Site d))) (T:Finset (Site d))
    (u:Fin a→fixedSpace C T) (O:DotIso (Site d)) (hC:imageBlock O i=C) (t:Fin a) :
    (invFrame i C T u O hC t).val ∈invSpace O i T:=by
  apply Submodule.mem_map.mpr
  exact ⟨(u t).val,by simpa [compSpace,hC,fixedSpace] using (u t).property,rfl⟩

theorem radical_prefix_pair (i j k:Fin 3) (hij:i≠j) (hik:i≠k) (hjk:j≠k)
    (C:Submodule K (Vec (Site d))) (T S:Finset (Site d))
    (u:Fin a→fixedSpace C T) (hl:l≤a) (O:DotIso (Site d)) (hC:imageBlock O i=C)
    (hr:∀ t:Fin l,∀v:fixedSpace C T,
      fixedCompression O j S (fixedSpace C T) (u (Fin.castLE hl t)) v=0)
    (t:Fin l) (b:Fin a) :
    let w:=invFrame i C T u O hC
    dotForm (readBlock (w (Fin.castLE hl t)).val j) (readBlock (w b).val j)=
      -dotForm (maskLin S (u (Fin.castLE hl t)).val) (u b).val ∧
    dotForm (readBlock (w (Fin.castLE hl t)).val k) (readBlock (w b).val k)=
      dotForm (u (Fin.castLE hl t)).val (u b).val+
        dotForm (maskLin S (u (Fin.castLE hl t)).val) (u b).val := by
  dsimp only [invFrame]
  have h:=hr t (u b)
  rw [fixedCompression_apply,←dot_inverse_block] at h
  constructor
  · exact eq_neg_of_add_eq_zero_left h
  · have hsplit:=dot_split_two i j k hij hik hjk
      (O.val.symm (u (Fin.castLE hl t)).val) (O.val.symm (u b).val)
      ((orthogonal_image_iff O i _).mp (hC ▸ (u (Fin.castLE hl t)).property.2))
    rw [dot_inverse,eq_neg_of_add_eq_zero_left h] at hsplit
    rw [hsplit]
    abel

theorem invFrame_prefixRank (i j k:Fin 3) (hij:i≠j) (hik:i≠k) (hjk:j≠k)
    (C:Submodule K (Vec (Site d))) (T:Finset (Site d))
    (u:Fin a→fixedSpace C T) (hu:LinearIndependent K u) (hl:l≤a)
    (O:DotIso (Site d)) (hC:imageBlock O i=C) (e:ℕ) (he:SlackGood O e) (hT:T.card≤2*d)
    (t:ℕ) (ht:t≤a) :
    let w:=invFrame i C T u O hC
    let D:=Submodule.span K (Set.range (fun b:Fin l=>w (Fin.castLE hl b)))
    let P:=Submodule.span K (Set.range (fun b:Fin t=>w (Fin.castLE ht b)))
    t+l≤Module.finrank K (P⊔(D.map (orthMask i j hij)⊔D.map (orthMask i k hik)) : Submodule K (OrthBlock (d:=d) i))+3*e := by
  dsimp only
  let w:=invFrame i C T u O hC
  let E:=OrthBlock (d:=d) i
  let D:=Submodule.span K (Set.range (fun b:Fin l=>w (Fin.castLE hl b)))
  let P:=Submodule.span K (Set.range (fun b:Fin t=>w (Fin.castLE ht b)))
  change t+l≤Module.finrank K (P⊔(D.map (orthMask i j hij)⊔D.map (orthMask i k hik)) : Submodule K E)+3*e
  have hW:=invFrame_independent i C T u hu O hC
  have hD:Module.finrank K D=l:=by
    have hh := finrank_span_eq_card (hW.comp (Fin.castLE hl) (Fin.castLE_injective hl))
    simpa [D,w,Function.comp_def] using hh
  have hP:Module.finrank K P=t:=by
    have hh := finrank_span_eq_card (hW.comp (Fin.castLE ht) (Fin.castLE_injective ht))
    simpa [P,w,Function.comp_def] using hh
  have hDle:D.map E.subtype≤ invSpace O i T:=by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    exact invFrame_mem i C T u O hC _
  have hPle:P.map E.subtype≤ invSpace O i T:=by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    exact invFrame_mem i C T u O hC _
  have hsplit (p:Fin 3) (hip:i≠p) :
      (D.map (orthMask i p hip)).map E.subtype = blockImage (D.map E.subtype) p := by
    rw [←Submodule.map_comp,blockImage,←Submodule.map_comp]
    congr 1
  have hh:=prefix_rank_lower O e he i j k hij hik hjk T hT (D.map E.subtype) (P.map E.subtype) hDle hPle
  rw [splitSpace,←hsplit j hij,←hsplit k hik,←Submodule.map_sup,←Submodule.map_sup] at hh
  -- rewrite rank via mapped sup
  rw [Submodule.finrank_map_subtype_eq,Submodule.finrank_map_subtype_eq] at hh
  rw [Submodule.finrank_map_subtype_eq] at hh
  exact hD ▸ hP ▸ hh

end
end QuantumCover
