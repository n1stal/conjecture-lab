module
public import CoreBasics
public import GenusModel
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid
noncomputable section
set_option linter.unusedSectionVars false
variable {E:Type*} [Fintype E] [DecidableEq E]

def loopGroup (M:Matroid E):Finset E := univ.filter M.IsLoop
def coloopGroup (M:Matroid E):Finset E := univ.filter M.IsColoop

@[simp] theorem mem_loopGroup {M:Matroid E}{e:E}:e∈loopGroup M ↔ M.IsLoop e := by simp [loopGroup]
@[simp] theorem mem_coloopGroup {M:Matroid E}{e:E}:e∈coloopGroup M ↔ M.IsColoop e := by simp [coloopGroup]
@[simp] theorem coe_loopGroup (M:Matroid E): (loopGroup M:Set E)=M.loops := by ext e; simp [Matroid.isLoop_iff]
@[simp] theorem coe_coloopGroup (M:Matroid E): (coloopGroup M:Set E)=M.coloops := by ext e; simp [Matroid.isColoop_iff_mem_coloops]

theorem rankN_cast (M:Matroid E)(S:Finset E): (rankN M S:ℕ∞)=M.eRk (S:Set E) :=
  ENat.natCast_toNat_eq_self.mpr (M.isRkFinite_set _).eRk_lt_top.ne

theorem rankN_mono (M:Matroid E){S T:Finset E}(h:S⊆T):rankN M S≤ rankN M T := by
  have he:=M.eRk_mono (show (S:Set E)⊆(T:Set E) from h)
  rw [← rankN_cast,← rankN_cast] at he
  exact_mod_cast he

theorem rankN_union_le (M:Matroid E)(S T:Finset E):rankN M (S∪T)≤ rankN M S+rankN M T := by
  have he:=M.eRk_union_le_eRk_add_eRk (S:Set E) (T:Set E)
  rw [←coe_union,← rankN_cast,← rankN_cast,← rankN_cast] at he
  exact_mod_cast he

theorem rankN_card_le (M:Matroid E)(S:Finset E):rankN M S≤S.card := by
  have he:=M.eRk_le_encard (S:Set E)
  rw [← rankN_cast,Set.encard_coe_eq_coe_finsetCard] at he
  exact_mod_cast he

theorem whole_rank (M:Matroid E)(hM:M.E=Set.univ):rankN M univ=M.eRank.toNat := by
  simp [rankN,←hM]

theorem rankN_coloop_insert (M:Matroid E)(S:Finset E)(e:E)(hc:M.IsColoop e)(hn:e∉S):
    rankN M (insert e S)=rankN M S+1 := by
  have h:=M.eRk_insert_eq_add_one (X:=(S:Set E)) ⟨hc.mem_ground,hc.notMem_closure_of_notMem hn⟩
  rw [←coe_insert,← rankN_cast,← rankN_cast] at h
  exact_mod_cast h

theorem rankN_union_coloops (M:Matroid E)(S C:Finset E)(hC:C⊆coloopGroup M)(hd:Disjoint S C):
    rankN M (S∪C)=rankN M S+C.card := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert e C he ih =>
    have hc:M.IsColoop e:=mem_coloopGroup.mp (hC (mem_insert_self _ _))
    have hC':C⊆coloopGroup M:=fun x hx=>hC (mem_insert_of_mem hx)
    have hd':Disjoint S C:=hd.mono_right (subset_insert _ _)
    have hn:e∉S∪C:=by
      intro h
      rcases mem_union.mp h with hS|hC
      · exact Finset.disjoint_left.mp hd hS (mem_insert_self _ _)
      · exact he hC
    rw [union_insert,rankN_coloop_insert M _ _ hc hn,ih hC' hd',card_insert_of_notMem he]
    omega

theorem rankN_remove_loops (M:Matroid E)(S:Finset E):
    rankN M (S\loopGroup M)=rankN M S := by
  have he:=M.eRk_eq_eRk_sdiff_eRk_le_zero (X:=(S:Set E)) (Y:=(loopGroup M:Set E)) (by
    rw [coe_loopGroup]
    exact (M.eRk_eq_zero_iff M.loops_subset_ground).mpr (fun _ hx=>hx) |>.le)
  rw [←coe_sdiff,← rankN_cast,← rankN_cast] at he
  exact_mod_cast he

theorem core_partition (M:Matroid E)(hM:M.E=Set.univ):
    coreElements M∪loopGroup M∪coloopGroup M=univ := by
  ext e
  simp only [mem_union,mem_coreElements,mem_loopGroup,mem_coloopGroup,mem_univ,iff_true]
  have he:e∈M.E:=by rw [hM];trivial
  by_cases hc:M.IsColoop e
  · tauto
  · by_cases hl:M.IsLoop e
    · tauto
    · have hn:M.IsNonloop e:=by rw [Matroid.isNonloop_iff]; exact ⟨hl,he⟩
      tauto

theorem loop_coloop_disjoint (M:Matroid E):Disjoint (loopGroup M) (coloopGroup M) := by
  apply Finset.disjoint_left.mpr
  intro e he hc
  exact (mem_loopGroup.mp he).not_isColoop (mem_coloopGroup.mp hc)

theorem core_loop_disjoint (M:Matroid E):Disjoint (coreElements M) (loopGroup M) := by
  apply Finset.disjoint_left.mpr
  intro e he hl
  exact (mem_coreElements.mp he).1.not_isLoop (mem_loopGroup.mp hl)

theorem core_coloop_disjoint (M:Matroid E):Disjoint (coreElements M) (coloopGroup M) := by
  apply Finset.disjoint_left.mpr
  intro e he hl
  exact (mem_coreElements.mp he).2 (mem_coloopGroup.mp hl)

theorem classOf_mem {M:Matroid E}{e:E}(he:e∈coreElements M):e∈classOf M e := mem_classOf.mpr ⟨he,rfl⟩

theorem classOf_subset_core (M:Matroid E)(e:E):classOf M e⊆coreElements M := fun _ hx=>(mem_classOf.mp hx).1

theorem classOf_eq_of_mem {M:Matroid E}{e f:E}(hf:f∈classOf M e):classOf M f=classOf M e := by
  ext x; simp [mem_classOf,(mem_classOf.mp hf).2]

theorem classOf_disjoint {M:Matroid E}{e f:E}(hn:classOf M e≠classOf M f):
    Disjoint (classOf M e) (classOf M f) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact hn ((classOf_eq_of_mem hx).symm.trans (classOf_eq_of_mem hy))

theorem classOf_rank {M:Matroid E}(hM:M.E=Set.univ){e:E}(he:e∈coreElements M):
    rankN M (classOf M e)=1 := by
  have he' := (mem_coreElements.mp he).1
  have hh:M.eRk ((classOf M e:Set E))=1:=by
    apply (M.eRk_eq_one_iff (by rw [hM];exact Set.subset_univ _)).mpr
    refine ⟨e,classOf_mem he,he',?_⟩
    intro x hx
    have heq := (mem_classOf.mp hx).2
    rw [←heq]
    apply M.mem_closure_of_mem'
    simp
  rw [← rankN_cast] at hh
  exact_mod_cast hh

theorem classOf_pair_rank {M:Matroid E}(hM:M.E=Set.univ){e f:E}(he:e∈coreElements M)
    (hf:f∈coreElements M)(hne:classOf M e≠classOf M f):
    rankN M (classOf M e∪classOf M f)=2 := by
  have hle:=rankN_union_le M (classOf M e) (classOf M f)
  rw [classOf_rank hM he,classOf_rank hM hf] at hle
  obtain ⟨hi,hne'⟩:M.Indep {e,f} ∧ e≠f:=(core_pair_indep_iff he hf).mpr hne
  have hr:rankN M {e,f}=2:=by
    have hh:=hi.eRk_eq_encard
    rw [show ({e,f}:Set E)=(↑({e,f}:Finset E):Set E) by simp,← rankN_cast,Set.encard_coe_eq_coe_finsetCard] at hh
    simp [hne'] at hh
    exact_mod_cast hh
  have hsub:({e,f}:Finset E)⊆classOf M e∪classOf M f:=by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact mem_union_left _ (classOf_mem he)
    · exact mem_union_right _ (classOf_mem hf)
  have hge:=rankN_mono M hsub
  omega

end
end GenusTutteStep
