module
public import NormPair
@[expose] public section
namespace LWWAlgebra
open Finset Classical
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {E:Type*} [Fintype E] [DecidableEq E] [LinearOrder E]

/-- A nested flag of m lower flats and its fixed top, one relative NBC
decoration per interval, and an optional innermost NBC subset. -/
abbrev RawState (E:Type*) (m:ℕ) :=
  (Fin (m+1)→Finset E) × (Fin m→Finset E) × Finset E

def Valid (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool)(a:RawState E m):Prop :=
  (∀ i,flat M (a.1 i)) ∧ Monotone a.1 ∧ a.1 (Fin.last m)=U ∧
  (∀ i:Fin m,good M (a.1 i.castSucc) (a.1 i.succ) (a.2.1 i)) ∧
  (if odd then good M ∅ (a.1 0) a.2.2 else a.2.2=∅)

abbrev State (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool) := {a:RawState E m // Valid M U m odd a}
instance stateFintype (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool):Fintype (State M U m odd):=Fintype.ofFinite _

theorem valid_flat (M:Matroid E){U:Finset E}{m:ℕ}{odd:Bool}{a:RawState E m}
    (h:Valid M U m odd a)(i:Fin (m+1)):flat M (a.1 i) := h.1 i

theorem valid_mono (M:Matroid E){U:Finset E}{m:ℕ}{odd:Bool}{a:RawState E m}
    (h:Valid M U m odd a):Monotone a.1 := h.2.1

theorem valid_top (M:Matroid E){U:Finset E}{m:ℕ}{odd:Bool}{a:RawState E m}
    (h:Valid M U m odd a):a.1 (Fin.last m)=U := h.2.2.1

theorem valid_within (M:Matroid E){U:Finset E}{m:ℕ}{odd:Bool}{a:RawState E m}
    (h:Valid M U m odd a)(i:Fin (m+1)):a.1 i⊆U := by
  rw [←valid_top M h]
  exact valid_mono M h (Fin.le_last i)

theorem valid_decor (M:Matroid E){U:Finset E}{m:ℕ}{odd:Bool}{a:RawState E m}
    (h:Valid M U m odd a)(i:Fin m):good M (a.1 i.castSucc) (a.1 i.succ) (a.2.1 i) := h.2.2.2.1 i

theorem valid_odd (M:Matroid E){U:Finset E}{m:ℕ}{a:RawState E m}
    (h:Valid M U m true a):good M ∅ (a.1 0) a.2.2 := by exact h.2.2.2.2

theorem valid_even (M:Matroid E){U:Finset E}{m:ℕ}{a:RawState E m}
    (h:Valid M U m false a):a.2.2=∅ := by exact h.2.2.2.2

def rawMerge (M:Matroid E){m:ℕ}(a b:RawState E m):RawState E m :=
  (fun i=>join M (a.1 i) (b.1 i),fun i=>a.2.1 i∪b.2.1 i,a.2.2∪b.2.2)

theorem rawMerge_comm (M:Matroid E){m:ℕ}(a b:RawState E m):
    rawMerge M a b=rawMerge M b a := by
  apply Prod.ext
  · funext i; exact join_comm _ _ _
  · apply Prod.ext
    · funext i; exact union_comm _ _
    · exact union_comm _ _

theorem rawMerge_assoc (M:Matroid E){m:ℕ}(a b c:RawState E m):
    rawMerge M (rawMerge M a b) c=rawMerge M a (rawMerge M b c) := by
  apply Prod.ext
  · funext i; exact join_assoc _ _ _ _
  · apply Prod.ext
    · funext i; exact union_assoc _ _ _
    · exact union_assoc _ _ _

def MergeOK (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool)(a b:RawState E m):Prop :=
  Valid M U m odd (rawMerge M a b) ∧
  (∀ i:Fin m,rk M ((rawMerge M a b).1 i.castSucc)=rk M (a.1 i.castSucc)+rk M (b.1 i.castSucc)) ∧
  (∀i:Fin m,Disjoint (a.2.1 i) (b.2.1 i)) ∧ Disjoint a.2.2 b.2.2

theorem mergeOK_comm (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool)(a b:RawState E m):
    MergeOK M U m odd a b ↔ MergeOK M U m odd b a := by
  unfold MergeOK
  rw [rawMerge_comm M a b]
  simp only [add_comm,disjoint_comm]

theorem join_self_flat (M:Matroid E)(U:Finset E)(hU:flat M U):join M U U=U := by
  unfold join; rw [union_self]; exact hU

/-- Intermediate merged state validity follows from validity after a further
merge. This is the coherence property of the actual relative NBC constraints. -/
theorem valid_middle (M:Matroid E)(hG:M.E=Set.univ)(U:Finset E)(hU:flat M U)
    (m:ℕ)(odd:Bool)(a b c:RawState E m)(ha:Valid M U m odd a)(hb:Valid M U m odd b)
    (hfinal:Valid M U m odd (rawMerge M (rawMerge M a b) c)):
    Valid M U m odd (rawMerge M a b) := by
  refine ⟨fun i=>join_flat M _ _,fun i j hij=>join_mono M (valid_mono M ha hij) (valid_mono M hb hij),?_,?_,?_⟩
  · change join M (a.1 (Fin.last m)) (b.1 (Fin.last m))=U
    rw [valid_top M ha,valid_top M hb,join_self_flat M U hU]
  · intro i
    let L := (rawMerge M a b).1 i.castSucc
    let W := (rawMerge M a b).1 i.succ
    let S := (rawMerge M a b).2.1 i
    let L' := (rawMerge M (rawMerge M a b) c).1 i.castSucc
    let W' := (rawMerge M (rawMerge M a b) c).1 i.succ
    let S' := (rawMerge M (rawMerge M a b) c).2.1 i
    have hLL:L⊆L' := subset_join_left M hG _ _
    have hWW:W⊆W' := subset_join_left M hG _ _
    have hSS:S⊆S' := subset_union_left
    have hg:good M L' W' S' := valid_decor M hfinal i
    have hsW:S⊆W := by
      apply union_subset
      · exact ((valid_decor M ha i).1.trans sdiff_subset).trans (subset_join_left M hG _ _)
      · exact ((valid_decor M hb i).1.trans sdiff_subset).trans (subset_join_right M hG _ _)
    have hsL:S⊆W\L := by
      intro e he
      refine mem_sdiff.mpr ⟨hsW he,?_⟩
      intro heL
      exact (mem_sdiff.mp (hg.1 (hSS he))).2 (hLL heL)
    exact good_backward M hG (join_flat M _ _) hLL hWW hsL (good_hered M hg hSS)
  · cases odd with
    | false =>
      change a.2.2∪b.2.2=∅
      rw [valid_even M ha,valid_even M hb,union_empty]
    | true =>
      change good M ∅ (join M (a.1 0) (b.1 0)) (a.2.2∪b.2.2)
      have hf:=valid_odd M hfinal
      have hh := good_hered M hf (show a.2.2∪b.2.2⊆(rawMerge M (rawMerge M a b) c).2.2 from subset_union_left)
      refine ⟨?_,?_⟩
      · rw [sdiff_empty]
        exact union_subset
          (((valid_odd M ha).1.trans sdiff_subset).trans (subset_join_left M hG _ _))
          (((valid_odd M hb).1.trans sdiff_subset).trans (subset_join_right M hG _ _))
      · intro e he
        exact hh.2 e (mem_sdiff.mpr ⟨subset_join_left M hG _ _ (mem_sdiff.mp he).1,(mem_sdiff.mp he).2⟩)

end
end LWWAlgebra
