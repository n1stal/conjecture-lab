import HereditaryDistance
import EcclesCompressionCore
import UCSizeProjection

/-! The complement of a true union-closed family is genuinely simply rooted.
Full root intervals are stripped of their root and remain present after the
actual x-first down-compression. Source draft, not a replay receipt. -/
namespace UCSizeStability
open Finset EcclesDimensionFree
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

theorem complement_simplyRooted (S : Finset α) {F:Family α} (hF:FalgasRavry.UnionClosed F) :
    SimplyRooted (S.powerset\F) := by
  classical
  intro A ha hn
  obtain ⟨hAs,hnot⟩:=mem_sdiff.mp ha
  have hsource : ¬(∀ i∈A, ∃Y∈F,Y⊆A ∧ i∈Y) := by
    intro h
    obtain ⟨i,hi⟩:=hn
    obtain ⟨U,hU,hUA,_⟩:=h i hi
    have fill (T:Finset α) (ht:T⊆A) : ∃Y∈F,T⊆Y ∧ Y⊆A := by
      induction T using Finset.induction_on with
      | empty => exact ⟨U,hU,empty_subset _,hUA⟩
      | @insert j T _ ih =>
        obtain ⟨V,hV,hVsub,hjV⟩:=h j (ht (mem_insert_self _ _))
        obtain ⟨X,hX,hTX,hXA⟩:=ih (fun a ha=>ht (mem_insert_of_mem ha))
        refine ⟨V∪X,hF _ hV _ hX,?_,union_subset hVsub hXA⟩
        intro y hy
        rcases mem_insert.mp hy with rfl|hh
        · exact mem_union_left _ hjV
        · exact mem_union_right _ (hTX hh)
    obtain ⟨Y,hY,haY,hYa⟩:=fill A Subset.rfl
    exact hnot ((Subset.antisymm hYa haY) ▸ hY)
  push Not at hsource
  obtain ⟨i,hi,hbad⟩:=hsource
  refine ⟨i,hi,?_⟩
  intro X hXA hiX
  refine mem_sdiff.mpr ⟨mem_powerset.mpr (hXA.trans (mem_powerset.mp hAs)),?_⟩
  intro hX
  exact hbad X hX hXA hiX

noncomputable def rootTail (B:Family α) (x:α) : Family α :=
  (rootFamily B x).image (fun A=>A.erase x)

def rootCone (x:α) (H:Family α) : Family α := H.image (insert x)

theorem rootTail_avoids (B:Family α) (x:α) : ∀ A∈rootTail B x,x∉A := by
  intro A ha
  obtain ⟨Y,_,rfl⟩:=mem_image.mp ha
  exact notMem_erase _ _

theorem rootTail_lower (B:Family α) (x:α) : IsLower (rootTail B x) := by
  classical
  intro A ha Z hZ
  obtain ⟨Y,hY,rfl⟩:=mem_image.mp ha
  obtain ⟨_,hyroot⟩:=mem_filter.mp hY
  have hn:x∉Z:=fun h=>notMem_erase x Y (hZ h)
  have hsub: insert x Z⊆Y := insert_subset_iff.mpr ⟨hyroot.1,hZ.trans (erase_subset _ _)⟩
  have hm: insert x Z∈B := hyroot.2 _ hsub (mem_insert_self _ _)
  refine mem_image.mpr ⟨insert x Z,mem_filter.mpr ⟨hm,mem_insert_self _ _,?_⟩,erase_insert hn⟩
  intro T hT hxT
  exact hyroot.2 _ (hT.trans hsub) hxT

theorem cone_tail_exact (B:Family α) (x:α) : rootCone x (rootTail B x)=rootFamily B x := by
  classical
  ext A
  constructor
  · intro ha
    obtain ⟨U,hu,rfl⟩:=mem_image.mp ha
    obtain ⟨Y,hY,rfl⟩:=mem_image.mp hu
    rwa [insert_erase (mem_filter.mp hY).2.1]
  · intro ha
    refine mem_image.mpr ⟨A.erase x,mem_image.mpr ⟨A,ha,rfl⟩,insert_erase (mem_filter.mp ha).2.1⟩

theorem tail_card (B:Family α) (x:α) : (rootTail B x).card=(rootFamily B x).card := by
  classical
  apply card_image_of_injOn
  intro U hu V hv he
  simpa only [insert_erase (mem_filter.mp hu).2.1,insert_erase (mem_filter.mp hv).2.1]
    using congrArg (insert x) he

variable [Fintype α]

theorem rootTail_in_press (B:Family α) (x:α): rootTail B x⊆pressDown B x := by
  classical
  intro A ha
  obtain ⟨U,hu,rfl⟩:=mem_image.mp ha
  exact lower_in_press B x (mem_filter.mp hu).1

private theorem lower_persists {H B:Family α} (hH:IsLower H) (hh:H⊆B) (i:α) :
    H⊆pressDown B i := by
  intro A ha
  exact retained_down B i (hh ha) (hh (hH _ ha _ (erase_subset _ _)))

theorem rootTail_in_first (B:Family α) (x:α) (l:List α) :
    rootTail B x⊆downImage B (l++[x]) := by
  induction l with
  | nil => simpa only [List.nil_append,downImage_cons,downImage_nil] using rootTail_in_press B x
  | cons i l ih =>
    rw [List.cons_append,downImage_cons]
    exact lower_persists (rootTail_lower B x) ih i

theorem down_preserves_support {J:Finset α} {B:Family α} (hs:Hered.support B J) (l:List α) :
    Hered.support (downImage B l) J := by
  intro A ha
  obtain ⟨Z,hZ,rfl⟩:=mem_image.mp ha
  exact (downTracked_sub B l Z).trans (hs _ hZ)

#print axioms complement_simplyRooted
#print axioms rootTail_in_first
end UCSizeStability
