module
public import FaceSplit
@[expose] public section
namespace LWWReal
open Finset Submodule Module Classical
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {E V:Type*} [Fintype E] [DecidableEq E]
variable [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]

theorem zeros_update (A:Finset E)(f:E→Fin 3)(e:E)(he:e∉A)(t:Fin 3) :
    zeros (insert e A) (Function.update f e t) = if t=1 then insert e (zeros A f) else zeros A f := by
  ext a
  by_cases ha:a=e
  · subst a; by_cases ht:t=1 <;> simp [zeros,ht,he]
  · by_cases ht:t=1 <;> simp [zeros,ht,ha,Function.update_of_ne]

theorem extend_realized_iff (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V)(A:Finset E)(f:E→Fin 3)(e:E)(he:e∉A)(t:Fin 3)
    (hf:realized L S A f) :
    realized L S (insert e A) (Function.update f e t) ↔ extendSign L S A f e t := by
  constructor
  · rintro ⟨_,x,hx,hxA⟩
    refine ⟨x,hx,fun a ha=>?_,?_⟩
    · exact (hxA a (mem_insert_of_mem ha)).trans (Function.update_of_ne (ne_of_mem_of_not_mem ha he) _ _)
    · simpa using hxA e (mem_insert_self e A)
  · rintro ⟨x,hx,hxA,hxe⟩
    refine ⟨?_,x,hx,?_⟩
    · intro a ha
      simp only [mem_insert,not_or] at ha
      rw [Function.update_of_ne ha.1]
      exact hf.1 a ha.2
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · simpa using hxe
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem ha he)]
        exact hxA a ha

theorem split_weight (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V)(A:Finset E)(f:E→Fin 3)(e:E)(he:e∉A)
    (hf:realized L S A f) :
    (∑ t:Fin 3, if extendSign L S A f e t then weight L S (zeros (insert e A) (Function.update f e t)) else 0)
    = weight L S (zeros A f) := by
  simp only [zeros_update A f e he,Fin.sum_univ_three]
  norm_num
  by_cases hz:zeroSpace L S (zeros A f)≤LinearMap.ker (L e)
  · have hh:=ext_zero_only L S A f e hf hz
    have heq : zeroSpace L S (insert e (zeros A f))=zeroSpace L S (zeros A f) := by
      rw [zeroSpace_insert,inf_eq_left.mpr hz]
    simp [hh,weight]
    exact congrArg (fun Z:Submodule ℝ V => (-1:ℤ)^(finrank ℝ ↥Z)) heq
  · have hw:=weight_cut L S (zeros A f) e hz
    by_cases h0:extendSign L S A f e 1
    · obtain ⟨hn,hp⟩:=ext_zero_both L S A f e hz h0
      simp [hn,hp,h0,hw]
    · have hnot : ¬(extendSign L S A f e 0 ∧ extendSign L S A f e 2) := fun h=>h0 (ext_both_zero L S A f e h.1 h.2)
      have hsome : extendSign L S A f e 0 ∨ extendSign L S A f e 2 := by
        obtain ⟨_,x,hx,hxA⟩:=hf
        have hx0:L e x≠0 := fun h=>h0 ⟨x,hx,hxA,(sign3_zero_iff _).2 h⟩
        rcases lt_or_gt_of_ne hx0 with h|h
        · exact Or.inl ⟨x,hx,hxA,(sign3_neg_iff _).2 h⟩
        · exact Or.inr ⟨x,hx,hxA,(sign3_pos_iff _).2 h⟩
      rcases hsome with h|h
      · have h2 : ¬extendSign L S A f e 2 := fun h2=>hnot ⟨h,h2⟩
        simp [h,h0,h2]
      · have hn : ¬extendSign L S A f e 0 := fun hn=>hnot ⟨hn,h⟩
        simp [h,h0,hn]

theorem split_face_sum (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V)(A:Finset E)(e:E)(he:e∉A) :
    (∑ f∈faces L S (insert e A),weight L S (zeros (insert e A) f)) =
    ∑ f∈faces L S A,weight L S (zeros A f) := by
  let D := (faces L S A).sigma (fun f=>(univ:Finset (Fin 3)).filter (extendSign L S A f e))
  have hrec : ∑ p∈D,weight L S (zeros (insert e A) (Function.update p.1 e p.2)) =
      ∑ f∈faces L S A,weight L S (zeros A f) := by
    unfold D
    rw [sum_sigma]
    apply sum_congr rfl
    intro f hf
    rw [sum_filter]
    exact split_weight L S A f e he ((mem_filter.mp hf).2)
  rw [←hrec]
  symm
  apply sum_bij (fun p _=>Function.update p.1 e p.2)
  · intro p hp
    have hp' := mem_sigma.mp hp
    exact mem_filter.mpr ⟨mem_univ _,(extend_realized_iff L S A p.1 e he p.2 (mem_filter.mp hp'.1).2).2 (mem_filter.mp hp'.2).2⟩
  · intro p hp q hq h
    have hfp := (mem_filter.mp (mem_sigma.mp hp).1).2.1 e he
    have hfq := (mem_filter.mp (mem_sigma.mp hq).1).2.1 e he
    have ht : p.2=q.2 := by simpa using congrFun h e
    have hf : p.1=q.1 := by
      funext a; by_cases ha:a=e
      · subst a; exact hfp.trans hfq.symm
      · simpa [Function.update_of_ne ha] using congrFun h a
    cases p; cases q; simp_all
  · intro g hg
    obtain ⟨hout,x,hx,hxA⟩:realized L S (insert e A) g := (mem_filter.mp hg).2
    let f := Function.update g e 1
    have hf : realized L S A f := by
      refine ⟨?_,x,hx,?_⟩
      · intro a ha
        by_cases ha':a=e
        · simp [f,ha']
        · dsimp [f]
          rw [Function.update_of_ne ha']
          exact hout a (by simp [ha',ha])
      · intro a ha
        dsimp [f]
        rw [Function.update_of_ne (ne_of_mem_of_not_mem ha he)]
        exact hxA a (mem_insert_of_mem ha)
    have ht : extendSign L S A f e (g e) := by
      refine ⟨x,hx,?_,hxA e (mem_insert_self e A)⟩
      intro a ha
      dsimp [f]
      rw [Function.update_of_ne (ne_of_mem_of_not_mem ha he)]
      exact hxA a (mem_insert_of_mem ha)
    refine ⟨⟨f,g e⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,hf⟩,mem_filter.mpr ⟨mem_univ _,ht⟩⟩,?_⟩
    funext a
    by_cases ha:a=e
    · subst a; simp [f]
    · simp [f,ha,Function.update_of_ne]
  · intro p hp; rfl

theorem signed_faces (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V)(A:Finset E) :
    (∑ f∈faces L S A, weight L S (zeros A f))=(-1:ℤ)^(finrank ℝ S) := by
  induction A using Finset.induction_on with
  | empty =>
    have heq : faces L S ∅={fun _:E=>1} := by
      ext f
      simp only [faces,mem_filter,mem_univ,true_and,mem_singleton,realized]
      constructor
      · intro h; funext a; exact h.1 a (by simp)
      · intro h; subst f; exact ⟨fun _ _=>rfl,0,S.zero_mem,by simp⟩
    rw [heq,sum_singleton]
    have hz : zeros (∅:Finset E) (fun _=>1)=∅ := by simp [zeros]
    rw [hz,weight,zeroSpace_empty]
  | @insert e A he ih => rw [split_face_sum L S A e he,ih]

end
end LWWReal
