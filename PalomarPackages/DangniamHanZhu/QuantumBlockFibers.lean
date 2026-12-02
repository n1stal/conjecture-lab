module
public import QuantumStabilizer
@[expose] public section
namespace QuantumCover
noncomputable section
open Finset LinearMap
set_option linter.unusedSectionVars false
variable {V:Type*} [Fintype V] [DecidableEq V]
lemma support_nd (S:Finset V) : (dotForm.restrict (supportSpace S)).Nondegenerate := by
  have h : ∀ x:supportSpace S,(∀ y:supportSpace S,dotForm (x:Vec V) (y:Vec V)=0)→x=0:=by
    intro x hx
    apply Subtype.ext
    funext v
    by_cases hv:v∈S
    · let e:Vec V:=Pi.single v 1
      have he:e∈supportSpace S:=by
        apply (mem_supportSpace S e).mpr
        intro j hj
        have hne:j≠v:=fun h=>hj (h.symm ▸ hv)
        simp [e,hne]
      have hz:=hx ⟨e,he⟩
      change dotForm (x:Vec V) e=0 at hz
      simpa [dot_apply,e,Pi.single_apply,mul_ite] using hz
    · exact (mem_supportSpace S x.1).mp x.2 v hv
  constructor
  · exact h
  · intro x hx
    apply h x
    intro y
    rw [dot_symm]
    exact hx y
lemma dot_symm_preserve (O:DotIso V) (x y:Vec V) :
    dotForm (O.1.symm x) (O.1.symm y)=dotForm x y := by
  have h:=O.2 (O.1.symm x) (O.1.symm y)
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at h
  exact h.symm
variable {d:ℕ}
lemma inv_mem_block_iff (O:DotIso (Site d)) (i:Fin 3) (x:Vec (Site d)) :
    O.1.symm x∈blockSpace d i ↔ x∈imageBlock O i := by
  constructor
  · intro h
    exact Submodule.mem_map.mpr ⟨_,h,O.1.apply_symm_apply x⟩
  · rintro ⟨y,hy,rfl⟩
    simpa using hy
lemma inv_mem_orth_iff (O:DotIso (Site d)) (i:Fin 3) (x:Vec (Site d)) :
    O.1.symm x∈dotForm.orthogonal (blockSpace d i) ↔ x∈dotForm.orthogonal (imageBlock O i) := by
  constructor
  · intro h y hy
    obtain ⟨z,hz,rfl⟩:=Submodule.mem_map.mp hy
    have he:=h z hz
    rw [←O.2 z (O.1.symm x),LinearEquiv.apply_symm_apply] at he
    exact he
  · intro h z hz
    have he:=h (O.1 z) (Submodule.mem_map.mpr ⟨z,hz,rfl⟩)
    rwa [←O.1.apply_symm_apply x,O.2] at he
def relativeIso (O₀ O:DotIso (Site d)) : FormIso (dotForm (V:=Site d)) :=
  ⟨O₀.1.trans O.1.symm,fun x y=>by
    change dotForm (O.1.symm (O₀.1 x)) (O.1.symm (O₀.1 y))=dotForm x y
    rw [dot_symm_preserve,O₀.2]⟩
lemma relativeIso_injective (O₀:DotIso (Site d)) : Function.Injective (relativeIso O₀) := by
  intro O Q h
  apply Subtype.ext
  have hh:O.1.symm=Q.1.symm:=by
    apply LinearEquiv.ext
    intro x
    have he:=congrArg (fun R:FormIso (dotForm (V:=Site d))=>R.1 (O₀.1.symm x)) h
    change O.1.symm (O₀.1 (O₀.1.symm x))=Q.1.symm (O₀.1 (O₀.1.symm x)) at he
    simpa using he
  simpa using congrArg LinearEquiv.symm hh
lemma relative_preserve_block {O₀ O:DotIso (Site d)} (i:Fin 3)
    (h:imageBlock O₀ i=imageBlock O i) (y:Vec (Site d)) (hy:y∈blockSpace d i) :
    (relativeIso O₀ O).1 y∈blockSpace d i := by
  apply (inv_mem_block_iff O i (O₀.1 y)).mpr
  rw [←h]
  exact Submodule.mem_map.mpr ⟨y,hy,rfl⟩
lemma relative_preserve_orth {O₀ O:DotIso (Site d)} (i:Fin 3)
    (h:imageBlock O₀ i=imageBlock O i) (y:Vec (Site d)) (hy:y∈dotForm.orthogonal (blockSpace d i)) :
    (relativeIso O₀ O).1 y∈dotForm.orthogonal (blockSpace d i) := by
  apply (inv_mem_orth_iff O i (O₀.1 y)).mpr
  rw [←h,←inv_mem_orth_iff]
  simpa using hy
lemma block_orth_dim (i:Fin 3) : Module.finrank K (dotForm.orthogonal (blockSpace d i))=2*d := by
  rw [LinearMap.BilinForm.finrank_orthogonal dot_nondegenerate,block_finrank,ambient_rank]
  omega
abbrev BlockFrameFiber (i:Fin 3) (C:Submodule K (Vec (Site d)))
    {a:ℕ} (u v:Fin a→Vec (Site d)) :=
  {O:DotIso (Site d) // imageBlock O i=C ∧ ∀ j,O.1.symm (u j)=v j}
theorem imageBlock_inverse_frame_fiber_le (i:Fin 3) (C:Submodule K (Vec (Site d)))
    {a:ℕ} (u:Fin a→Vec (Site d)) (hu:LinearIndependent K u)
    (horth:∀ j,u j∈dotForm.orthogonal C) (v:Fin a→Vec (Site d)) (ha:a≤2*d) :
    Nat.card (BlockFrameFiber i C u v)≤
      2^(gramExp d d+(gramExp (2*d) (2*d)-gramExp (2*d) a)) := by
  by_cases h:Nonempty (BlockFrameFiber i C u v)
  · let O₀:=Classical.choice h
    let P:=blockSpace d i
    let x:Fin a→dotForm.orthogonal P:=fun j=>⟨O₀.1.1.symm (u j),by
      apply (inv_mem_orth_iff O₀.1 i (u j)).mpr
      rw [O₀.2.1]
      exact horth j⟩
    have hx:LinearIndependent K x:=by
      apply LinearIndependent.of_comp (dotForm.orthogonal P).subtype
      exact hu.map' O₀.1.1.symm.toLinearMap (LinearMap.ker_eq_bot_of_injective O₀.1.1.symm.injective)
    have ha':a≤Module.finrank K (dotForm.orthogonal P):=by simpa [P,block_orth_dim] using ha
    let f:BlockFrameFiber i C u v→StabilizerPrefix dotForm P x:=fun O=>
      ⟨relativeIso O₀.1 O.1,relative_preserve_block i (O₀.2.1.trans O.2.1.symm),
        relative_preserve_orth i (O₀.2.1.trans O.2.1.symm),fun j=>by
          change O.1.1.symm (O₀.1.1 (O₀.1.1.symm (u j)))=O₀.1.1.symm (u j)
          rw [LinearEquiv.apply_symm_apply,O.2.2,O₀.2.2]⟩
    have hi:Function.Injective f:=by
      intro O Q hh
      apply Subtype.ext
      exact relativeIso_injective O₀.1 (congrArg Subtype.val hh)
    have :Finite (StabilizerPrefix dotForm P x):=Finite.of_injective Subtype.val Subtype.val_injective
    have hc:=Nat.card_le_card_of_injective f hi
    have hnd:(dotForm.restrict P).Nondegenerate:=support_nd (block d i)
    have hh:=hc.trans (stabilizerPrefix_card dotForm dot_nondegenerate dot_refl P hnd x hx ha')
    simpa [P,block_finrank,block_orth_dim] using hh
  · rw [Nat.card_eq_zero.mpr (Or.inl (not_nonempty_iff.mp h))]
    exact Nat.zero_le _
theorem imageBlock_fiber_le (i:Fin 3) (C:Submodule K (Vec (Site d))) :
    Nat.card {O:DotIso (Site d) // imageBlock O i=C}≤
      2^(gramExp d d+gramExp (2*d) (2*d)) := by
  let u:Fin 0→Vec (Site d):=Fin.elim0
  have hu:LinearIndependent K u:=linearIndependent_empty_type
  have horth:∀ j,u j∈dotForm.orthogonal C:=fun j=>Fin.elim0 j
  let f:{O:DotIso (Site d) // imageBlock O i=C}→BlockFrameFiber i C u u:=
    fun O=>⟨O.1,O.2,fun j=>Fin.elim0 j⟩
  have hi:Function.Injective f:=fun _ _ h=>Subtype.ext (congrArg (fun w:BlockFrameFiber i C u u=>w.1) h)
  have hh:=(Nat.card_le_card_of_injective f hi).trans
    (imageBlock_inverse_frame_fiber_le i C u hu horth u (Nat.zero_le _))
  simpa [gramExp] using hh
#print axioms imageBlock_fiber_le
#print axioms imageBlock_inverse_frame_fiber_le
end
end QuantumCover
