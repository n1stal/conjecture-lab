module
public import AnchorGeometry
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid
noncomputable section
set_option linter.unusedSectionVars false
variable {E:Type*} [Fintype E] [DecidableEq E] {m:ℕ}

def meetingClasses (A:Fin m→Finset E)(S:Finset E):Finset (Fin m) :=
  univ.filter (fun i=>(S∩A i).Nonempty)

@[simp] theorem mem_meetingClasses {A:Fin m→Finset E}{S:Finset E}{i:Fin m}:
    i∈meetingClasses A S ↔ (S∩A i).Nonempty := by simp [meetingClasses]

theorem rankN_core_union (M:Matroid E)(hM:M.E=Set.univ){s:Fin m→ℕ}(a:AnchorData M m s)(S:Finset E):
    rankN M (S∩coreElements M)=rankN M ((meetingClasses a.val S).biUnion a.val) := by
  let T := (meetingClasses a.val S).biUnion a.val
  have hle : S∩coreElements M⊆T:=by
    intro x hx
    obtain ⟨hxS,hxc⟩:=mem_inter.mp hx
    have hh:x∈(univ:Finset (Fin m)).biUnion a.val:=by rw [anchor_union_core M a]; exact hxc
    obtain ⟨i,_,hxi⟩:=mem_biUnion.mp hh
    exact mem_biUnion.mpr ⟨i,mem_meetingClasses.mpr ⟨x,mem_inter.mpr ⟨hxS,hxi⟩⟩,hxi⟩
  have hcl:(T:Set E)⊆M.closure (↑(S∩coreElements M):Set E):=by
    intro x hx
    obtain ⟨i,hi,hxi⟩:=mem_biUnion.mp hx
    obtain ⟨y,hy⟩:=mem_meetingClasses.mp hi
    obtain ⟨e,_,he⟩:=anchor_class M a i
    have hyc:y∈coreElements M:=anchor_core_subset M a i (mem_inter.mp hy).2
    have hys:y∈S∩coreElements M:=mem_inter.mpr ⟨(mem_inter.mp hy).1,hyc⟩
    have hxc : x∈classOf M e := he ▸ hxi
    have hy' : y∈classOf M e := he ▸ (mem_inter.mp hy).2
    have heq : M.closure {x}=M.closure {y}:=
      (mem_classOf.mp hxc).2.trans (mem_classOf.mp hy').2.symm
    apply M.closure_mono (Set.singleton_subset_iff.mpr hys)
    rw [←heq]
    exact M.mem_closure_of_mem' (by simp) (by rw [hM]; trivial)
  have h₁:=rankN_mono M hle
  have h₂:=M.eRk_mono hcl
  rw [M.eRk_closure_eq,← rankN_cast,← rankN_cast] at h₂
  exact le_antisymm h₁ (by exact_mod_cast h₂)

theorem rankN_anchor_formula (M:Matroid E)(hM:M.E=Set.univ){s:Fin m→ℕ}
    (a:AnchorData M m s)(S:Finset E):
    rankN M S=rankN M ((meetingClasses a.val S).biUnion a.val)+(S∩coloopGroup M).card := by
  have hset:S\loopGroup M=(S∩coreElements M)∪(S∩coloopGroup M):=by
    ext x
    simp only [mem_sdiff,mem_loopGroup,mem_union,mem_inter,mem_coreElements,mem_coloopGroup]
    have hnon : M.IsNonloop x ↔ ¬M.IsLoop x:=by
      rw [Matroid.isNonloop_iff]
      simp [hM]
    rw [hnon]
    have hc : M.IsColoop x→¬M.IsLoop x:=fun h=>h.isNonloop.not_isLoop
    tauto
  have hdis:Disjoint (S∩coreElements M) (S∩coloopGroup M):=
    (core_coloop_disjoint M).mono inter_subset_right inter_subset_right
  rw [← rankN_remove_loops M S,hset,rankN_union_coloops M _ _ inter_subset_right hdis,
    rankN_core_union M hM a S]

end
end GenusTutteStep
