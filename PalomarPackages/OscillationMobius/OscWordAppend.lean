module
public import OscWordOrder
@[expose] public section
namespace Oscillation

theorem wordChild_append {a b q:List Block} :
    q∈wordChildren (a++b) ↔
      (∃ a',a'∈wordChildren a ∧ q=a'++b) ∨
      (∃ b',b'∈wordChildren b ∧ q=a++b') := by
  induction a generalizing q with
  | nil => simp [wordChildren]
  | cons x a ih =>
    simp only [List.cons_append,wordChildren,List.mem_append,List.mem_map,List.mem_range]
    constructor
    · rintro (⟨j,hj,rfl⟩|⟨r,hr,rfl⟩)
      · exact Or.inl ⟨splitBlock x j++a,Or.inl ⟨j,hj,rfl⟩,by simp [List.append_assoc]⟩
      · rcases ih.mp hr with ⟨a',ha',rfl⟩|⟨b',hb',rfl⟩
        · exact Or.inl ⟨x::a',Or.inr ⟨a',ha',rfl⟩,rfl⟩
        · exact Or.inr ⟨b',hb',rfl⟩
    · rintro (⟨a',⟨j,hj,rfl⟩|⟨r,hr,rfl⟩,rfl⟩|⟨b',hb',rfl⟩)
      · exact Or.inl ⟨j,hj,by simp [List.append_assoc]⟩
      · exact Or.inr ⟨r++b,ih.mpr (Or.inl ⟨r,hr,rfl⟩),rfl⟩
      · exact Or.inr ⟨a++b',ih.mpr (Or.inr ⟨b',hb',rfl⟩),rfl⟩

theorem wordOccurs_trans {a b c:List Block} (hab:WordOccurs a b) (hbc:WordOccurs b c) :
    WordOccurs a c := by
  induction hbc with
  | refl => exact hab
  | step hr _ ih => exact .step hr ih

theorem wordOccurs_append_left {a a':List Block} (h:WordOccurs a' a) (b:List Block) :
    WordOccurs (a'++b) (a++b) := by
  induction h with
  | refl => exact .refl
  | step hr _ ih => exact .step (wordChild_append.mpr (Or.inl ⟨_,hr,rfl⟩)) ih

theorem wordOccurs_append_right {b b':List Block} (h:WordOccurs b' b) (a:List Block) :
    WordOccurs (a++b') (a++b) := by
  induction h with
  | refl => exact .refl
  | step hr _ ih => exact .step (wordChild_append.mpr (Or.inr ⟨_,hr,rfl⟩)) ih

theorem wordOccurs_append {a a' b b':List Block} (ha:WordOccurs a' a) (hb:WordOccurs b' b) :
    WordOccurs (a'++b') (a++b) :=
  wordOccurs_trans (wordOccurs_append_right hb a') (wordOccurs_append_left ha b)

theorem wordOccurs_split {q p:List Block} (h:WordOccurs q p) :
    ∀ a b:List Block,p=a++b →
      ∃ a' b',q=a'++b' ∧ WordOccurs a' a ∧ WordOccurs b' b := by
  induction h with
  | refl =>
    intro a b he
    exact ⟨a,b,he,.refl,.refl⟩
  | @step p r hr hq ih =>
    intro a b he
    rw [he] at hr
    rcases wordChild_append.mp hr with ⟨a',ha',rfl⟩|⟨b',hb',rfl⟩
    · obtain ⟨u,v,huv,hu,hv⟩:=ih a' b rfl
      exact ⟨u,v,huv,.step ha' hu,hv⟩
    · obtain ⟨u,v,huv,hu,hv⟩:=ih a b' rfl
      exact ⟨u,v,huv,hu,.step hb' hv⟩

theorem wordOccurs_size {p q:List Block} (h:WordOccurs q p) :
    sizeSum q≤sizeSum p ∧ (sizeSum q=sizeSum p→q=p) := by
  induction h with
  | refl => exact ⟨le_rfl,fun _=>rfl⟩
  | step hr _ ih =>
    have hs:=wordChild_size hr
    exact ⟨by omega,fun he=>by omega⟩

theorem empty_occurs_aux (n:ℕ) (p:List Block) (hp:∀ b∈p,b.Valid) (hn:sizeSum p≤n) :
    WordOccurs [] p := by
  induction n generalizing p with
  | zero =>
    cases p with
    | nil => exact .refl
    | cons a p =>
      have hpos:0<a.size := (hp a (by simp)).1
      change a.size+sizeSum p≤0 at hn
      omega
  | succ n ih =>
    cases p with
    | nil => exact .refl
    | cons a p =>
      have ha:0<a.size := (hp a (by simp)).1
      have hstep : splitBlock a 0++p∈wordChildren (a::p) := by
        simp only [wordChildren,List.mem_append,List.mem_map,List.mem_range]
        exact Or.inl ⟨0,ha,rfl⟩
      have hs:=wordChild_size hstep
      exact .step hstep (ih _ (wordChild_valid hp hstep) (by omega))

theorem empty_occurs (p:List Block) (hp:∀ b∈p,b.Valid) : WordOccurs [] p :=
  empty_occurs_aux (sizeSum p) p hp le_rfl

#print axioms wordOccurs_split
#print axioms wordOccurs_append
#print axioms empty_occurs
end Oscillation
