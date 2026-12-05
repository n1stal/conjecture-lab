module
public import FSSInputPaths
@[expose] public section

/-! Odd maximum-orbit center fields, without a global fixed free coordinate.
The local to global argument uses a monotone projection invariant along patches. -/
namespace FSS1986
open Finset
open scoped Classical

/-- The two words of a cube edge, fixing all coordinates other than j. -/
def EdgeWord {ι : Type*} (j : ι) (c a : ι → Bool) : Prop :=
  ∀ h, h ≠ j → a h = c h

/-- A pair has at most one differing bit on the specified projection. -/
def OneDiffOn {ι : Type*} (U : Finset ι) (a b : ι → Bool) : Prop :=
  ∀ h ∈ U, ∀ k ∈ U, h ≠ k → a h ≠ b h → a k = b k

def freeWord {ι : Type*} [DecidableEq ι] (j : ι) (c : ι → Bool) (v : Bool) :
    ι → Bool := fun h => if h = j then v else c h

@[simp] theorem freeWord_at {ι : Type*} [DecidableEq ι]
    (j : ι) (c : ι → Bool) (v : Bool) : freeWord j c v j = v := by
  simp [freeWord]

theorem freeWord_off {ι : Type*} [DecidableEq ι]
    {j h : ι} (c : ι → Bool) (v : Bool) (hh : h ≠ j) :
    freeWord j c v h = c h := by simp [freeWord,hh]

theorem edgeWord_freeWord {ι : Type*} [DecidableEq ι]
    (j : ι) (c : ι → Bool) (v : Bool) : EdgeWord j c (freeWord j c v) := by
  intro h hh
  exact freeWord_off c v hh

theorem edgeWord_center {ι : Type*} (j : ι) (c : ι → Bool) : EdgeWord j c c := by
  intro h hh
  rfl

theorem oneDiffOn_symm {ι : Type*} {U : Finset ι} {a b : ι → Bool}
    (h : OneDiffOn U a b) : OneDiffOn U b a := by
  intro i hi j hj hij hne
  exact (h i hi j hj hij (Ne.symm hne)).symm

theorem oneDiffOn_mono {ι : Type*} {U T : Finset ι} {a b : ι → Bool}
    (h : OneDiffOn T a b) (hUT : U ⊆ T) : OneDiffOn U a b := by
  intro i hi j hj hij hne
  exact h i (hUT hi) j (hUT hj) hij hne

theorem oneDiffOn_congr {ι : Type*} {U : Finset ι} {a b a' b' : ι → Bool}
    (h : OneDiffOn U a b)
    (ha : ∀ i ∈ U, a i = a' i) (hb : ∀ i ∈ U, b i = b' i) :
    OneDiffOn U a' b' := by
  intro i hi j hj hij hne
  have hne' : a i ≠ b i := by
    rw [ha i hi,hb i hi]
    exact hne
  rw [← ha j hj,← hb j hj]
  exact h i hi j hj hij hne'

theorem edgeWord_self_compatible {ι : Type*} {j : ι} {c a b : ι → Bool}
    (ha : EdgeWord j c a) (hb : EdgeWord j c b) (U : Finset ι) :
    OneDiffOn U a b := by
  intro i hi k hk hik hne
  have hij : i = j := by
    by_contra h
    exact hne ((ha i h).trans (hb i h).symm)
  have hkj : k ≠ j := by
    intro h
    exact hik (hij.trans h.symm)
  exact (ha k hkj).trans (hb k hkj).symm

/-- If the target's free coordinate is not erased, diameter one forces every
source word to have a matching target word on the whole remaining projection. -/
theorem edge_match_off {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hji : j ≠ i) (c a : ι → Bool)
    (h : ∀ b, EdgeWord j c b → OneDiffOn (univ.erase i) a b) :
    ∃ b, EdgeWord j c b ∧ ∀ k, k ≠ i → a k = b k := by
  refine ⟨freeWord j c (a j),edgeWord_freeWord j c (a j),?_⟩
  intro k hki
  by_cases hkj : k = j
  · subst k
    simp
  · have hw : EdgeWord j c (freeWord j c (!a j)) :=
      edgeWord_freeWord j c (!a j)
    have hd : a j ≠ freeWord j c (!a j) j := by
      rw [freeWord_at]
      cases a j <;> decide
    have he := h _ hw j (mem_erase.mpr ⟨hji,mem_univ _⟩) k
      (mem_erase.mpr ⟨hki,mem_univ _⟩) (Ne.symm hkj) hd
    simpa [freeWord,hkj] using he

/-- If two projected edges survive erasure and one is contained in the other,
their free coordinates agree. -/
theorem edge_label_of_match_off {ι : Type*} [DecidableEq ι]
    {i j k : ι} (hji : j ≠ i) (c d : ι → Bool)
    (h : ∀ a, EdgeWord j c a →
      ∃ b, EdgeWord k d b ∧ ∀ v, v ≠ i → a v = b v) :
    j = k := by
  by_contra hjk
  obtain ⟨b₀,hb₀,h₀⟩ := h (freeWord j c false) (edgeWord_freeWord j c false)
  obtain ⟨b₁,hb₁,h₁⟩ := h (freeWord j c true) (edgeWord_freeWord j c true)
  have hf : false = d j := by
    calc
      false = freeWord j c false j := (freeWord_at _ _ _).symm
      _ = b₀ j := h₀ j hji
      _ = d j := hb₀ j hjk
  have ht : true = d j := by
    calc
      true = freeWord j c true j := (freeWord_at _ _ _).symm
      _ = b₁ j := h₁ j hji
      _ = d j := hb₁ j hjk
  have hne : (false : Bool) ≠ true := by decide
  exact hne (hf.trans ht.symm)

/-- The exact local restrictions on free labels and fixed bits of two edges.
When both erased labels are free, the last conclusion is the remaining
one-coordinate condition; otherwise every common fixed bit is unchanged. -/
theorem edge_labels_local {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j k : ι} (c d : ι → Bool)
    (h : ∀ a b, EdgeWord j c a → EdgeWord k d b →
      OneDiffOn (univ.erase i) a b) :
    (j ≠ k → j = i ∨ k = i) ∧
    ((j ≠ i ∨ k ≠ i) → ∀ v, v ≠ i → v ≠ j → v ≠ k → c v = d v) ∧
    OneDiffOn (univ.erase i) c d := by
  refine ⟨?_,?_,h c d (edgeWord_center j c) (edgeWord_center k d)⟩
  · intro hjk
    by_cases hji : j = i
    · exact Or.inl hji
    by_cases hki : k = i
    · exact Or.inr hki
    exfalso
    apply hjk
    apply edge_label_of_match_off hji c d
    intro a ha
    exact edge_match_off hki d a (fun b hb => h a b ha hb)
  · intro hs v hvi hvj hvk
    rcases hs with hji | hki
    · obtain ⟨a,ha,hm⟩ := edge_match_off hji c d
        (fun a ha => oneDiffOn_symm (h a d ha (edgeWord_center k d)))
      exact (ha v hvj).symm.trans (hm v hvi).symm
    · obtain ⟨b,hb,hm⟩ := edge_match_off hki d c
        (fun b hb => h c b (edgeWord_center j c) hb)
      exact (hm v hvi).trans (hb v hvk)

section Fields

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : ι → Type*}
variable (j : (∀ i,Q i) → ι) (c : (∀ i,Q i) → ι → Bool)
variable (hlocal : ∀ x y i, SameOff x y i → ∀ a b,
  EdgeWord (j x) (c x) a → EdgeWord (j y) (c y) b →
  OneDiffOn (univ.erase i) a b)

include hlocal

/-- Patching a disjoint set of coordinates preserves compatibility on the
unpatched projection. The additional invariant says that, until the free
coordinate has been processed, the initial projected edge is contained in
the current projected edge. Once it is processed, the projection can only
shrink. -/
theorem edgeField_patch_invariant (x y : ∀ i,Q i) (U S : Finset ι)
    (hUS : Disjoint U S) :
    (∀ a b, EdgeWord (j x) (c x) a →
      EdgeWord (j (patch x y S)) (c (patch x y S)) b →
      OneDiffOn U a b) ∧
    (j (patch x y S) ∉ S → ∀ a, EdgeWord (j x) (c x) a →
      ∃ b, EdgeWord (j (patch x y S)) (c (patch x y S)) b ∧
        ∀ v ∈ U, a v = b v) := by
  induction S using Finset.induction_on with
  | empty =>
      simp only [patch_empty]
      refine ⟨?_,?_⟩
      · intro a b ha hb
        exact edgeWord_self_compatible ha hb U
      · intro _ a ha
        exact ⟨a,ha,fun _ _ => rfl⟩
  | @insert i S hi ih =>
      have hd : Disjoint U S := by
        apply Finset.disjoint_left.mpr
        intro z hz hzs
        exact Finset.disjoint_left.mp hUS hz (mem_insert_of_mem hzs)
      have hiU : i ∉ U := by
        intro hiu
        exact Finset.disjoint_left.mp hUS hiu (mem_insert_self i S)
      have hU : U ⊆ univ.erase i := by
        intro v hv
        apply mem_erase.mpr
        refine ⟨?_,mem_univ _⟩
        intro hvi
        exact hiU (hvi ▸ hv)
      let u := patch x y S
      let v := patch x y (insert i S)
      have hstep : SameOff u v i := patch_insert_sameOff x y S i
      have hcross : ∀ a b, EdgeWord (j u) (c u) a →
          EdgeWord (j v) (c v) b → OneDiffOn (univ.erase i) a b :=
        hlocal u v i hstep
      have hprev := ih hd
      change (∀ a b, EdgeWord (j x) (c x) a →
          EdgeWord (j u) (c u) b → OneDiffOn U a b) ∧
        (j u ∉ S → ∀ a, EdgeWord (j x) (c x) a →
          ∃ b, EdgeWord (j u) (c u) b ∧ ∀ w ∈ U, a w = b w) at hprev
      change (∀ a b, EdgeWord (j x) (c x) a →
          EdgeWord (j v) (c v) b → OneDiffOn U a b) ∧
        (j v ∉ insert i S → ∀ a, EdgeWord (j x) (c x) a →
          ∃ b, EdgeWord (j v) (c v) b ∧ ∀ w ∈ U, a w = b w)
      by_cases hj : j u ∈ S
      · have hji : j u ≠ i := by
          intro he
          exact hi (he ▸ hj)
        have hprocessed : j v ∈ insert i S := by
          by_cases he : j u = j v
          · exact mem_insert_of_mem (he ▸ hj)
          · rcases (edge_labels_local (c u) (c v) hcross).1 he with hbad | hv
            · exact (hji hbad).elim
            · rw [hv]
              exact mem_insert_self _ _
        refine ⟨?_,?_⟩
        · intro a b ha hb
          obtain ⟨b',hb',hm⟩ := edge_match_off hji (c u) b
            (fun q hq => oneDiffOn_symm (hcross q b hq hb))
          apply oneDiffOn_congr (hprev.1 a b' ha hb')
          · intro w _
            rfl
          · intro w hw
            exact (hm w (mem_erase.mp (hU hw)).1).symm
        · intro hbad
          exact (hbad hprocessed).elim
      · refine ⟨?_,?_⟩
        · intro a b ha hb
          obtain ⟨a',ha',hm⟩ := hprev.2 hj a ha
          apply oneDiffOn_congr (oneDiffOn_mono (hcross a' b ha' hb) hU)
          · intro w hw
            exact (hm w hw).symm
          · intro w _
            rfl
        · intro hnew a ha
          have hvi : j v ≠ i := by
            intro he
            exact hnew (he.symm ▸ mem_insert_self i S)
          obtain ⟨a',ha',hm⟩ := hprev.2 hj a ha
          obtain ⟨b,hb,hn⟩ := edge_match_off hvi (c v) a'
            (fun b hb => hcross a' b ha' hb)
          refine ⟨b,hb,?_⟩
          intro w hw
          exact (hm w hw).trans (hn w (mem_erase.mp (hU hw)).1)

/-- The promised global compatibility follows from tests at pairs of quotient
points differing in only one input. No fixed choice of free coordinate is
imposed. -/
theorem edgeField_local_global : ∀ x y a b,
    EdgeWord (j x) (c x) a → EdgeWord (j y) (c y) b →
    OneDiffOn (univ.filter (fun i => x i = y i)) a b := by
  classical
  intro x y a b ha hb
  let U : Finset ι := univ.filter (fun i => x i = y i)
  let S : Finset ι := univ.filter (fun i => x i ≠ y i)
  have hd : Disjoint U S := by
    apply Finset.disjoint_left.mpr
    intro i hi his
    exact (mem_filter.mp his).2 (mem_filter.mp hi).2
  have hp : patch x y S = y := by
    funext i
    by_cases he : x i = y i
    · simp [patch,S,he]
    · simp [patch,S,he]
  have hi := (edgeField_patch_invariant j c hlocal x y U S hd).1
  rw [hp] at hi
  exact hi a b ha hb

end Fields
end FSS1986
