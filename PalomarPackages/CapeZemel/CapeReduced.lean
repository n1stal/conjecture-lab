module
public import CapeCharacter

@[expose] public section
namespace CapeZemel
noncomputable section
open Equiv
variable {n : ℕ}

theorem swap_compare_other {i j x y : Fin n} (hadj : j.val=i.val+1)
    (hxy : ¬ (x=i ∧ y=j)) (hyx : ¬ (x=j ∧ y=i)) :
    Equiv.swap i j x < Equiv.swap i j y ↔ x<y := by
  have hne : i≠j := by intro he; subst j; omega
  have hS : ¬ (i∈({x,y}:Column n) ∧ j∈({x,y}:Column n)) := by
    intro h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h.1 with h1|h1 <;> rcases h.2 with h2|h2
    · exact hne (h1.trans h2.symm)
    · exact hxy ⟨h1.symm,h2.symm⟩
    · exact hyx ⟨h2.symm,h1.symm⟩
    · exact hne (h1.trans h2.symm)
  exact adjacent_swap_order ({x,y}:Column n) hadj hS x (by simp) y (by simp)

def inversionSet (w : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1<p.2 ∧ w p.2<w p.1)

theorem inversionSet_asc {w : Equiv.Perm (Fin n)} {i j : Fin n}
    (hadj : j.val=i.val+1) (hasc : w.symm i < w.symm j) :
    inversionSet (w.trans (Equiv.swap i j)) =
      insert (w.symm i,w.symm j) (inversionSet w) := by
  have hij : i<j := by change i.val < j.val; omega
  ext p
  rw [Finset.mem_insert]
  unfold inversionSet
  rw [Finset.mem_filter,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and,Equiv.trans_apply]
  by_cases hxy : w p.1=i ∧ w p.2=j
  · have hp : p=(w.symm i,w.symm j) := Prod.ext
      (by rw [←hxy.1,w.symm_apply_apply]) (by rw [←hxy.2,w.symm_apply_apply])
    subst p
    simp [hij,hasc]
  by_cases hyx : w p.1=j ∧ w p.2=i
  · have hp : p=(w.symm j,w.symm i) := Prod.ext
      (by rw [←hyx.1,w.symm_apply_apply]) (by rw [←hyx.2,w.symm_apply_apply])
    subst p
    have hn : w.symm j ≠ w.symm i := ne_of_gt hasc
    simp [hasc.not_gt,hn]
  have hne : p≠(w.symm i,w.symm j) := by
    intro h; subst p; exact hxy (by simp)
  rw [swap_compare_other hadj (fun h=>hyx ⟨h.2,h.1⟩) (fun h=>hxy ⟨h.2,h.1⟩)]
  simp [hne]

theorem inversionCount_asc {w : Equiv.Perm (Fin n)} {i j : Fin n}
    (hadj : j.val=i.val+1) (hasc : w.symm i < w.symm j) :
    inversionCount (w.trans (Equiv.swap i j)) = inversionCount w+1 := by
  change (inversionSet (w.trans (Equiv.swap i j))).card=(inversionSet w).card+1
  rw [inversionSet_asc hadj hasc,Finset.card_insert_of_notMem]
  simp [inversionSet]
  have h : i<j := by change i.val<j.val; omega
  exact by intro _; exact h.le

theorem inversionCount_desc {w : Equiv.Perm (Fin n)} {i j : Fin n}
    (hadj : j.val=i.val+1) (hdesc : w.symm j < w.symm i) :
    inversionCount w = inversionCount (w.trans (Equiv.swap i j))+1 := by
  let wp := w.trans (Equiv.swap i j)
  have hwp : wp.symm i < wp.symm j := by simpa [wp] using hdesc
  have h := inversionCount_asc hadj hwp
  have he : wp.trans (Equiv.swap i j)=w := by
    ext x; simp [wp]
  rwa [he] at h

theorem inversionCount_step_le {w : Equiv.Perm (Fin n)} {i j : Fin n}
    (hadj : j.val=i.val+1) :
    inversionCount (w.trans (Equiv.swap i j)) ≤ inversionCount w+1 := by
  have hne : i≠j := by intro he; subst j; omega
  rcases lt_or_gt_of_ne (fun h => hne (w.symm.injective h)) with h | h
  · rw [inversionCount_asc hadj h]
  · have he := inversionCount_desc hadj h; omega

theorem inversionCount_word_le (word : List (Fin n × Fin n))
    (hAdj : ∀ ij∈word, ij.2.val=ij.1.val+1) :
    inversionCount (wordPermutation word) ≤ word.length := by
  induction word with
  | nil =>
    have he : inversionSet (Equiv.refl (Fin n)) = ∅ := by
      ext p
      unfold inversionSet
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ,true_and,Equiv.refl_apply,Finset.notMem_empty,iff_false]
      exact fun h=>h.1.not_gt h.2
    change (inversionSet (Equiv.refl (Fin n))).card ≤ 0
    simp [he]
  | cons p word ih =>
    have ht : ∀ ij∈word, ij.2.val=ij.1.val+1 :=
      fun ij h => hAdj ij (List.mem_cons_of_mem _ h)
    have ha := hAdj p (List.mem_cons_self)
    rcases p with ⟨i,j⟩
    change j.val=i.val+1 at ha
    change inversionCount ((wordPermutation word).trans (Equiv.swap i j))≤word.length+1
    exact (inversionCount_step_le ha).trans (Nat.add_le_add_right (ih ht) 1)

theorem reduced_tail_asc (word : List (Fin n × Fin n)) (i j : Fin n)
    (hAdj : ∀ ij∈(i,j)::word, ij.2.val=ij.1.val+1)
    (hlen : inversionCount (wordPermutation ((i,j)::word))=word.length+1) :
    inversionCount (wordPermutation word)=word.length ∧
      (wordPermutation word).symm i<(wordPermutation word).symm j := by
  have ht : ∀ ij∈word, ij.2.val=ij.1.val+1 :=
    fun ij h => hAdj ij (List.mem_cons_of_mem _ h)
  have ha := hAdj (i,j) (List.mem_cons_self)
  change j.val=i.val+1 at ha
  have hle := inversionCount_word_le word ht
  have hstep := inversionCount_step_le (w:=wordPermutation word) ha
  change inversionCount ((wordPermutation word).trans (Equiv.swap i j))=word.length+1 at hlen
  have htail : inversionCount (wordPermutation word)=word.length := by omega
  refine ⟨htail,?_⟩
  have hne : i≠j := by intro he; subst j; simp at ha
  rcases lt_or_gt_of_ne (fun h => hne ((wordPermutation word).symm.injective h)) with h | h
  · exact h
  · have he := inversionCount_desc ha h
    omega

theorem replaceTwo_bounded (η : Fin n → ℕ) (i j : Fin n) (a b : ℕ)
    (hη : ∀ x,η x≤2) (ha : a≤2) (hb : b≤2) :
    ∀ x, replaceTwo η i j a b x≤2 := by
  intro x
  by_cases hxj : x=j
  · subst x; simp [replaceTwo,hb]
  by_cases hxi : x=i
  · subst x; simp [replaceTwo,hxj,ha]
  simp [replaceTwo,hxj,hxi,hη]

theorem demazureStep_congr (i j : Fin n) (f g : (Fin n → ℕ) → ℤ)
    (h : ∀ η, (∀ x,η x≤2) → f η=g η)
    (η : Fin n → ℕ) (hη : ∀ x,η x≤2) :
    demazureStep i j f η=demazureStep i j g η := by
  have h1 := hη i
  have h2 := hη j
  have ha : η i=0 ∨ η i=1 ∨ η i=2 := by omega
  have hb : η j=0 ∨ η j=1 ∨ η j=2 := by omega
  have he := h η hη
  have hrep (a b : ℕ) (ha : a≤2) (hb : b≤2) :=
    h (replaceTwo η i j a b) (replaceTwo_bounded η i j a b hη ha hb)
  rcases ha with ha|ha|ha <;> rcases hb with hb|hb|hb <;>
    simp only [demazureStep,ha,hb,he,hrep 1 0 (by omega) (by omega),
      hrep 2 0 (by omega) (by omega),hrep 0 2 (by omega) (by omega),
      hrep 2 1 (by omega) (by omega)]

/-- Exact Demazure character coefficient equality, independently proved by
bracket matchings (not relying on standard monomial theory). -/
theorem matchingCoeff_word (word : List (Fin n × Fin n)) (k l : ℕ)
    (hkl : k≤l) (hl : l≤n)
    (hAdj : ∀ ij∈word,ij.2.val=ij.1.val+1)
    (hlen : inversionCount (wordPermutation word)=word.length) :
    ∀ η : Fin n → ℕ, (∀ x,η x≤2) →
      matchingCoeff (wordPermutation word) k l η =
        demazureCoefficient word k l η := by
  induction word with
  | nil =>
    intro η hη
    exact matchingCoeff_identity k l hkl hl η hη
  | cons p word ih =>
    rcases p with ⟨i,j⟩
    have ht : ∀ ij∈word, ij.2.val=ij.1.val+1 :=
      fun ij h => hAdj ij (List.mem_cons_of_mem _ h)
    have ha := hAdj (i,j) (List.mem_cons_self)
    change j.val=i.val+1 at ha
    have hta := reduced_tail_asc word i j hAdj hlen
    intro η hη
    change matchingCoeff ((wordPermutation word).trans (Equiv.swap i j)) k l η =
      demazureStep i j (demazureCoefficient word k l) η
    rw [matchingCoeff_step ha hta.2 k l η (hη i) (hη j)]
    exact demazureStep_congr i j _ _ (ih ht hta.1) η hη

theorem matchingCoeff_eq_source (w : Equiv.Perm (Fin n)) (word : List (Fin n × Fin n))
    (k l : ℕ) (hr : ReducedWord w word) (hkl : k≤l) (hl : l≤n)
    (η : Fin n → ℕ) (hη : ∀ x,η x≤2) :
    matchingCoeff w k l η = demazureCoefficient word k l η := by
  rw [←hr.1]
  exact matchingCoeff_word word k l hkl hl hr.2.2 (by rw [hr.1]; exact hr.2.1.symm) η hη

end
end CapeZemel
#print axioms CapeZemel.matchingCoeff_eq_source
