module
public import RankCore
@[expose] public section
namespace LWWAlgebra
open Finset Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {E:Type*} [Fintype E] [DecidableEq E] [LinearOrder E]

def tail (e:E)(S:Finset E):Finset E:=S.filter (fun x=>e < x)

/-- NBC condition for the restriction to U contracted by L, in closure form.
If L is a flat this is the usual externally inactive/ broken-circuit-free
condition. It also handles nonflat L: an outside loop makes the set empty. -/
def good (M:Matroid E)(L U S:Finset E):Prop :=
  S⊆U\L ∧ ∀e∈U\L,e∉cl M (L∪tail e S)

theorem tail_mono {e:E}{S T:Finset E}(h:S⊆T):tail e S⊆tail e T := filter_subset_filter _ h

theorem good_hered (M:Matroid E){L U S T:Finset E}(h:good M L U T)(hST:S⊆T):good M L U S :=
  ⟨hST.trans h.1,fun e he hc=>h.2 e he (cl_mono M (union_subset_union Subset.rfl (tail_mono hST)) hc)⟩

theorem good_empty_flat (M:Matroid E)(L U:Finset E)(hL:flat M L):good M L U ∅ := by
  refine ⟨empty_subset _,?_⟩
  intro e he
  have hn := (mem_sdiff.mp he).2
  rw [show tail e (∅:Finset E)=∅ from by simp [tail],union_empty,hL]
  exact hn

theorem good_rank (M:Matroid E)(hG:M.E=Set.univ)(L U S:Finset E)(h:good M L U S):
    rk M (L∪S)=rk M L+S.card := by
  classical
  revert h
  refine Finset.strongInductionOn S ?_
  intro S ih h
  by_cases hS:S.Nonempty
  · let e:=S.min' hS
    have he:e∈S:=min'_mem _ _
    have htail : tail e S=S.erase e := by
      ext x
      simp only [tail,mem_filter,mem_erase]
      constructor
      · rintro ⟨hx,hlt⟩; exact ⟨ne_of_gt hlt,hx⟩
      · rintro ⟨hne,hx⟩
        exact ⟨hx,lt_of_le_of_ne (min'_le _ _ hx) (Ne.symm hne)⟩
    have hSm : S.erase e ⊂ S := erase_ssubset he
    have hr:=ih (S.erase e) hSm (good_hered M h (erase_subset _ _))
    have hn:=h.2 e (h.1 he)
    rw [htail] at hn
    have heq : insert e (L∪S.erase e)=L∪S := by
      ext x
      simp only [mem_insert,mem_union,mem_erase]
      constructor
      · rintro (rfl|hx|⟨_,hx⟩)
        · exact Or.inr he
        · exact Or.inl hx
        · exact Or.inr hx
      · rintro (hx|hx)
        · exact Or.inr (Or.inl hx)
        · by_cases hxe:x=e
          · exact Or.inl hxe
          · exact Or.inr (Or.inr ⟨hxe,hx⟩)
    rw [←heq,rk_insert_not_cl M hG _ e hn,hr,card_erase_of_mem he]
    have hpos:=card_pos.mpr hS
    omega
  · have hE:S=∅:=not_nonempty_iff_eq_empty.mp hS
    simp [hE]

theorem good_upper (M:Matroid E){L U U' S:Finset E}(hU:flat M U)(hL:L⊆U)(hUU:U⊆U')
    (h:good M L U S):good M L U' S := by
  refine ⟨h.1.trans (sdiff_subset_sdiff_left L hUU),?_⟩
  intro e he hcl
  by_cases heU:e∈U
  · exact h.2 e (mem_sdiff.mpr ⟨heU,(mem_sdiff.mp he).2⟩) hcl
  · have hs: L∪tail e S⊆U := union_subset hL ((filter_subset _ _).trans (h.1.trans sdiff_subset))
    have hc:=cl_mono M hs hcl
    rw [hU] at hc
    exact heU hc

/-- Good relative sets in a more contracted minor remain good in an earlier
flat interval (provided they lie in that interval). -/
theorem good_backward (M:Matroid E)(hG:M.E=Set.univ)
    {L L' U U' S:Finset E}(hL:flat M L)(hLL:L⊆L')(hUU:U⊆U')
    (hsub:S⊆U\L)(h:good M L' U' S):good M L U S := by
  refine ⟨hsub,?_⟩
  intro e he hcl
  by_cases heL:e∈L'
  · let B:=tail e S
    have hB:good M L' U' B := good_hered M h (filter_subset _ _)
    have hrB:=good_rank M hG L' U' B hB
    have he0:e∉cl M L := by rw [hL]; exact (mem_sdiff.mp he).2
    have hri:=rk_insert_not_cl M hG L e he0
    have hrX:=rk_insert_cl M (L∪B) e hcl
    have hcap:insert e L⊆(insert e (L∪B))∩L' := by
      intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact mem_inter.mpr ⟨mem_insert_self _ _,heL⟩
      · exact mem_inter.mpr ⟨mem_insert_of_mem (mem_union_left _ hx),hLL hx⟩
    have hcapr:=rk_mono M hcap
    have hunion:insert e (L∪B)∪L'=L'∪B := by
      ext x
      simp only [mem_union,mem_insert]
      constructor
      · rintro ((rfl|hx|hx)|hx)
        · exact Or.inl heL
        · exact Or.inl (hLL hx)
        · exact Or.inr hx
        · exact Or.inl hx
      · rintro (hx|hx)
        · exact Or.inr hx
        · exact Or.inl (Or.inr (Or.inr hx))
    have hs:=rk_submod M (insert e (L∪B)) L'
    rw [hunion,hrX,hrB] at hs
    have hbound:=rk_union_card M L B
    omega
  · have he' : e∈U'\L' := mem_sdiff.mpr ⟨hUU (mem_sdiff.mp he).1,heL⟩
    exact h.2 e he' (cl_mono M (union_subset_union hLL Subset.rfl) hcl)

end
end LWWAlgebra
