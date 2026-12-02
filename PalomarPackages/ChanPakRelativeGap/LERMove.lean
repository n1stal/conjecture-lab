module
public import LERGap
@[expose] public section
open Finset
namespace LER
set_option linter.unusedSectionVars false
section
variable {V:Type*} [PartialOrder V] [DecidableEq V] [DecidableRel ((·≤·):V→V→Prop)]
lemma split_last {p:V→Prop} {l:List V} (h:∃ y∈l,p y) :
    ∃ a y b,l=a++y::b ∧ p y ∧ ∀ z∈b,¬p z := by
  classical
  induction l with
  | nil=> simp at h
  | cons z l ih =>
    by_cases hh:∃ y∈l,p y
    · obtain ⟨a,y,b,he,hy,hb⟩:=ih hh
      exact ⟨z::a,y,b,by simp [he],hy,hb⟩
    · refine ⟨[],z,l,by simp,?_,?_⟩
      · obtain ⟨y,hy,hpy⟩:=h
        rcases List.mem_cons.mp hy with h|h
        · subst y; exact hpy
        · exact False.elim (hh ⟨y,h,hpy⟩)
      · intro a ha hpa
        exact hh ⟨a,ha,hpa⟩
lemma split_first {p:V→Prop} {l:List V} (h:∃ y∈l,p y) :
    ∃ a y b,l=a++y::b ∧ p y ∧ ∀ z∈a,¬p z := by
  classical
  induction l with
  | nil=> simp at h
  | cons z l ih=>
    by_cases hz:p z
    · exact ⟨[],z,l,by simp,hz,by simp⟩
    · have hh:∃ y∈l,p y:=by
        obtain ⟨y,hy,hpy⟩:=h
        rcases List.mem_cons.mp hy with h|h
        · subst y; exact False.elim (hz hpy)
        · exact ⟨y,h,hpy⟩
      obtain ⟨a,y,b,he,hy,ha⟩:=ih hh
      exact ⟨z::a,y,b,by simp [he],hy,by simpa [hz] using ha⟩
lemma mem_cut {v:V} {l:List V} {u:V} (h:u∈cut v l) : u∈l :=
  (List.rdropWhile_prefix (nonlower v) l).sublist.subset h
lemma mem_suffix {v:V} {l:List V} {u:V} (h:u∈suffix v l) : u∈l :=
  (List.rtakeWhile_suffix (nonlower v) l).sublist.subset h
lemma gap_head_of_split {v:V} {A B:List V} {y:V}
    (ha:∀ h:A≠[], A.getLast h<v) (hb:∀ u∈y::B,¬u<v) :
    gapHead v (A++y::B)=some y := by
  simp only [gapHead,suffix_id_append v A (y::B) ha hb,List.head?_cons]
lemma pairwise_move_right {a b c:List V} {y:V}
    (h:(a++(y::(b++c))).Pairwise (fun x y=>¬y≤x)) (hb:∀ u∈b,¬y≤u) :
    (a++b++y::c).Pairwise (fun x y=>¬y≤x) := by
  rw [List.pairwise_append,List.pairwise_append]
  have h1 := List.pairwise_append.mp h
  have ha:=h1.1
  have h2:=List.pairwise_cons.mp h1.2.1
  have h3:=List.pairwise_append.mp h2.2
  refine ⟨⟨ha,h3.1,?_⟩,List.pairwise_cons.mpr ⟨?_,h3.2.1⟩,?_⟩
  · intro x hx z hz
    exact h1.2.2 x hx z (by simp [hz])
  · intro z hz
    exact h2.1 z (by simp [hz])
  · intro x hx z hz
    rcases List.mem_append.mp hx with hx|hx
    · exact h1.2.2 x hx z (by
        rcases List.mem_cons.mp hz with rfl|hz
        · simp
        · simp [hz])
    · rcases List.mem_cons.mp hz with he|hz
      · subst z; exact hb _ hx
      · exact h3.2.2 x hx z hz
lemma pairwise_move_left {a b c:List V} {y:V}
    (h:(a++b++y::c).Pairwise (fun x y=>¬y≤x)) (hb:∀ u∈b,¬u≤y) :
    (a++(y::(b++c))).Pairwise (fun x y=>¬y≤x) := by
  rw [List.pairwise_append,List.pairwise_cons,List.pairwise_append]
  have h1:=List.pairwise_append.mp h
  have h2:=List.pairwise_append.mp h1.1
  have h3:=List.pairwise_cons.mp h1.2.1
  refine ⟨h2.1,⟨?_,⟨h2.2.1,h3.2,?_⟩⟩,?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · exact hb _ hz
    · exact h3.1 _ hz
  · intro x hx z hz
    exact h1.2.2 x (List.mem_append_right a hx) z (by simp [hz])
  · intro x hx z hz
    rcases List.mem_cons.mp hz with he|hz
    · subst z; exact h1.2.2 x (List.mem_append_left b hx) _ (by simp)
    · rcases List.mem_append.mp hz with hz|hz
      · exact h2.2.2 x hx z hz
      · exact h1.2.2 x (List.mem_append_left b hx) z (by simp [hz])
lemma move_perm (a b c:List V) (y:V) : (a++(y::(b++c))).Perm (a++b++y::c) := by
  simp only [List.append_assoc]
  exact ((List.perm_middle (l₁:=b) (l₂:=c) (a:=y)).append_left a).symm
end
end LER
