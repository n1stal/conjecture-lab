module
public import SSGraphBase
public import SSGraphLCP

@[expose] public section
namespace SSGraphIntersections

open Finset
open scoped Classical

/-- A deterministic choice only when the candidate continuation is unique.
The arbitrary rows themselves need not be paths or grids. -/
noncomputable def selectUnique {α : Type} (P:α→Prop) : Option α :=
  if h : ∃! x,P x then some (Classical.choose h) else none

lemma selectUnique_some {α : Type} {P:α→Prop} {x:α} :
    selectUnique P=some x ↔ P x ∧ ∀ y,P y→y=x := by
  classical
  unfold selectUnique
  split
  · rename_i h
    have hx := Classical.choose_spec h
    constructor
    · intro he
      have h' : Classical.choose h=x := Option.some.inj he
      rw [←h']
      exact hx
    · rintro ⟨hp,hu⟩
      exact congrArg some (hu _ hx.1)
  · rename_i h
    constructor
    · simp
    · rintro ⟨hp,hu⟩
      exact (h ⟨x,hp,hu⟩).elim

noncomputable def nextPath {n : ℕ} (G:Graph n) (p v:Vtx n) : Option (Vtx n) :=
  selectUnique (fun w=>adj G v w ∧ w≠p)

lemma nextPath_some {n : ℕ} {G:Graph n} {p v w:Vtx n} :
    nextPath G p v=some w ↔
      (adj G v w ∧ w≠p) ∧ ∀ z,adj G v z ∧ z≠p→z=w :=
  selectUnique_some

lemma nextPath_of_two {n : ℕ} {G:Graph n} {p v w:Vtx n}
    (hdeg:deg G v≤2) (hp:adj G v p) (hw:adj G v w) (hne:p≠w) :
    nextPath G p v=some w := by
  have hsub : ({p,w}:Finset (Vtx n))⊆neighbors G v := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact mem_neighbors.mpr hp
    · exact mem_neighbors.mpr hw
  have hcard : ({p,w}:Finset (Vtx n)).card=2 := by simp [hne]
  have hneigh : ({p,w}:Finset (Vtx n))=neighbors G v := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hcard]
    exact hdeg
  apply nextPath_some.mpr
  refine ⟨⟨hw,hne.symm⟩,?_⟩
  intro z hz
  have hm : z∈({p,w}:Finset (Vtx n)) := by rw [hneigh];exact mem_neighbors.mpr hz.1
  simp only [mem_insert,mem_singleton] at hm
  exact hm.resolve_left hz.2

/-- Existence of a simple quadrilateral containing the incoming and
candidate outgoing edges through v. Adjacent endpoint inequalities in
the callers ensure all four vertices are distinct. -/
def coSquare {n : ℕ} (G:Graph n) (p v w:Vtx n) : Prop :=
  ∃ z,z≠v ∧ adj G p z ∧ adj G w z

noncomputable def nextGrid {n : ℕ} (G:Graph n) (p v:Vtx n) : Option (Vtx n) :=
  selectUnique (fun w=>adj G v w ∧ w≠p ∧ ¬coSquare G p v w)

lemma nextGrid_some {n : ℕ} {G:Graph n} {p v w:Vtx n} :
    nextGrid G p v=some w ↔
      (adj G v w ∧ w≠p ∧ ¬coSquare G p v w) ∧
      ∀ z,adj G v z ∧ z≠p ∧ ¬coSquare G p v z→z=w :=
  selectUnique_some

/-- Finite fuel suffices. Shared portions of paths or grid rays are
simple and have length at most n, hence no need to test revisits. -/
def walk {α : Type} (step:α→α→Option α) : ℕ→α→α→List α
  | 0,_,_ => []
  | f+1,p,v => match step p v with
    | none => []
    | some w => w::walk step f v w

lemma lcp_walk_zero {α:Type} [DecidableEq α] (f g:α→α→Option α)
    (fuel:ℕ) (p v:α)
    (h:∀ w,¬(f p v=some w ∧ g p v=some w)) :
    lcp (walk f fuel p v) (walk g fuel p v)=0 := by
  cases fuel with
  | zero => rfl
  | succ t =>
    cases hf:f p v <;> cases hg:g p v
    · simp [walk,hf,hg]
    · simp [walk,hf,hg]
    · simp [walk,hf,hg]
    · rename_i x y
      have hne:x≠y := fun he=>(h x ⟨hf,by rw [he];exact hg⟩)
      simp [walk,hf,hg,lcp,hne]

/-- Exact common-prefix length if two deterministic walks agree through
a known chain and cannot agree on the next edge at its terminal point. -/
theorem lcp_walk_chain {α:Type} [DecidableEq α] (f g:α→α→Option α)
    (P:ℕ→α) (L fuel:ℕ) (hFuel:L≤fuel)
    (hStep:∀j<L,f (P j) (P (j+1))=some (P (j+2)) ∧
                 g (P j) (P (j+1))=some (P (j+2)))
    (hEnd:∀w,¬(f (P L) (P (L+1))=some w ∧
                 g (P L) (P (L+1))=some w)) :
    lcp (walk f fuel (P 0) (P 1)) (walk g fuel (P 0) (P 1))=L := by
  induction L generalizing P fuel with
  | zero =>
    exact lcp_walk_zero f g fuel (P 0) (P 1) (by simpa using hEnd)
  | succ l ih =>
    cases fuel with
    | zero => omega
    | succ t =>
      obtain ⟨hf,hg⟩:=hStep 0 (by omega)
      let Q : ℕ→α := fun j=>P (j+1)
      have hqStep : ∀j<l,f (Q j) (Q (j+1))=some (Q (j+2)) ∧
                         g (Q j) (Q (j+1))=some (Q (j+2)) := by
        intro j hj
        exact hStep (j+1) (by omega)
      have hqEnd : ∀w,¬(f (Q l) (Q (l+1))=some w ∧
                           g (Q l) (Q (l+1))=some w) := by
        simpa [Q,Nat.add_assoc] using hEnd
      have htail:=ih Q t (by omega) hqStep hqEnd
      change lcp (walk f t (P 1) (P 2)) (walk g t (P 1) (P 2))=l at htail
      simp [walk,hf,hg,lcp,htail] <;> omega

noncomputable def pathWord {n:ℕ} (G:Graph n) (p v:Vtx n) : List (Vtx n) :=
  walk (nextPath G) n p v

noncomputable def gridWord {n:ℕ} (G:Graph n) (p v:Vtx n) : List (Vtx n) :=
  v::walk (nextGrid G) n p v

end SSGraphIntersections
