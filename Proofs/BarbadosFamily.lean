module

public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

namespace Barbados.Family

variable {V W : Type} {n k : ℕ}

/-!
# Clique deletion in 5-holed graphs

The uniform construction in sections 2–4 of *Making 5-holed graphs chordal by
deleting cliques*. The separate file `Proofs/Barbados.lean` checks the explicit
21-vertex example. Here we work over arbitrary finite vertex types so the
induction can keep all the old vertices and add eight new ones.
-/

/-- A simple undirected graph. -/
structure Graph (V : Type) where
  Adj : V → V → Prop
  sym : ∀ {x y}, Adj x y → Adj y x
  loopless : ∀ x, ¬ Adj x x

variable {G : Graph V} {D : V → Prop} {x : ℕ → V}

def Clique (G : Graph V) (C : V → Prop) : Prop :=
  ∀ {a b}, C a → C b → a ≠ b → G.Adj a b

/-- Connectivity after induced deletion, expressed by the absence of a
nontrivial partition without a crossing edge. -/
def ConstantOnEdges (G : Graph V) (D f : V → Prop) : Prop :=
  ∀ {a b}, ¬ D a → ¬ D b → G.Adj a b → (f a ↔ f b)

def ConnectedAfter (G : Graph V) (D : V → Prop) : Prop :=
  ∀ f, ConstantOnEdges G D f → ∀ a b, ¬ D a → ¬ D b → (f a ↔ f b)

def Connected (G : Graph V) : Prop :=
  Nonempty V ∧ ConnectedAfter G (fun _ => False)

def NoCliqueCutset (G : Graph V) : Prop :=
  ∀ C, Clique G C → ConnectedAfter G C

/-- A cyclic listing of n distinct vertices. Only indices below n matter.
Adjacency is required exactly for cyclically consecutive indices. -/
structure Hole (G : Graph V) (n : ℕ) (x : ℕ → V) : Prop where
  size : 4 ≤ n
  unique : ∀ {i j}, i < n → j < n → x i = x j → i = j
  edge : ∀ {i j}, i < n → j < n →
    (G.Adj (x i) (x j) ↔
      i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j + 1 = n) ∨ (j = 0 ∧ i + 1 = n))

def FiveHoled (G : Graph V) : Prop := ∀ n x, Hole G n x → n = 5

def ChordalAfter (G : Graph V) (D : V → Prop) : Prop :=
  ∀ n x, Hole G n x → ∃ i < n, D (x i)

def Deletes (G : Graph V) (k : ℕ) : Prop :=
  ∃ C : Fin k → V → Prop, (∀ i, Clique G (C i)) ∧ ChordalAfter G (fun v => ∃ i, C i v)

/-- An indexed family of disjoint induced pentagons with no edges between them. -/
structure Packing (G : Graph V) (k : ℕ) where
  cycle : Fin k → ℕ → V
  hole : ∀ i, Hole G 5 (cycle i)
  apart : ∀ {i j}, i ≠ j → ∀ {a b}, a < 5 → b < 5 →
    cycle i a ≠ cycle j b ∧ ¬ G.Adj (cycle i a) (cycle j b)

def IndependentIn (G : Graph V) (D : V → Prop) (k : ℕ) : Prop :=
  ∃ f : Fin k → V, (∀ i, D (f i)) ∧
    ∀ {i j}, i ≠ j → f i ≠ f j ∧ ¬ G.Adj (f i) (f j)

theorem Packing.independent (P : Packing G k) (h : ChordalAfter G D) :
    IndependentIn G D k := by
  obtain ⟨pick, chosen⟩ := Classical.axiomOfChoice (fun i => h 5 (P.cycle i) (P.hole i))
  exact ⟨fun i => P.cycle i (pick i), fun i => (chosen i).2,
    fun {i j} e => P.apart e (chosen i).1 (chosen j).1⟩

theorem Packing.lower (P : Packing G k) (h : Deletes G n) : k ≤ n := by
  obtain ⟨C, cl, del⟩ := h
  obtain ⟨f, hits, sep⟩ := P.independent del
  obtain ⟨label, hl⟩ := Classical.axiomOfChoice hits
  have inj : Function.Injective label := by
    intro i j e
    by_contra ne
    have hj : C (label i) (f j) := e.symm ▸ hl j
    exact (sep ne).2 (cl _ (hl i) hj (sep ne).1)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective label inj

namespace Hole

theorem distinct (h : Hole G n x) {i j : ℕ} (a : i < n) (b : j < n) (ne : i ≠ j) :
    x i ≠ x j := fun eq => ne (h.unique a b eq)

theorem next (h : Hole G n x) {i : ℕ} (a : i + 1 < n) :
    G.Adj (x i) (x (i+1)) :=
  (h.edge (by omega) a).mpr (.inl rfl)

theorem ends (h : Hole G n x) : G.Adj (x 0) (x (n-1)) := by
  have := h.size
  exact (h.edge (by omega) (by omega)).mpr (by omega)

theorem first (h : Hole G n x) : G.Adj (x 0) (x 1) :=
  h.next (by have := h.size; omega)

theorem noSkip (h : Hole G n x) {i j : ℕ} (a : i + 1 < j) (b : j < n)
    (c : i ≠ 0 ∨ j + 1 < n) : ¬ G.Adj (x i) (x j) := by
  intro e
  have := (h.edge (by omega) b).mp e
  omega

theorem across (h : Hole G n x) : ¬ G.Adj (x 1) (x (n-1)) :=
  h.noSkip (by have := h.size; omega) (by have := h.size; omega) (by omega)

def shift (n a i : ℕ) := if i + a < n then i + a else i + a - n

theorem rotate (h : Hole G n x) {a : ℕ} (ha : a < n) :
    Hole G n (fun i => x (shift n a i)) := by
  have bound : ∀ i < n, shift n a i < n := by
    intro i hi
    unfold shift
    split <;> omega
  refine ⟨h.size, ?_, ?_⟩
  · intro i j hi hj e
    have eq := h.unique (bound i hi) (bound j hj) e
    unfold shift at eq
    split_ifs at eq <;> omega
  · intro i j hi hj
    rw [h.edge (bound i hi) (bound j hj)]
    unfold shift
    split_ifs <;> omega

theorem reverse (h : Hole G n x) :
    Hole G n (fun i => x (if i = 0 then 0 else n - i)) := by
  have bound : ∀ i < n, (if i = 0 then 0 else n - i) < n := by
    intro i hi
    split <;> omega
  refine ⟨h.size, ?_, ?_⟩
  · intro i j hi hj e
    have eq := h.unique (bound i hi) (bound j hj) e
    split_ifs at eq <;> omega
  · intro i j hi hj
    rw [h.edge (bound i hi) (bound j hj)]
    have big := h.size
    by_cases ia : i = 0 <;> by_cases ja : j = 0 <;> simp [ia, ja] <;> omega

theorem atVertex (h : Hole G n x) {a : ℕ} (ha : a < n) :
    ∃ y, Hole G n y ∧ y 0 = x a ∧ ∀ i < n, ∃ j < n, y i = x j := by
  refine ⟨_, h.rotate ha, ?_, ?_⟩
  · simp [shift, ha]
  · intro i hi
    exact ⟨shift n a i, by unfold shift; split <;> omega, rfl⟩

end Hole

/-- The extra local condition at the two marked cliques is useful in a
hole through r. After two steps t,v,w without a chord from t into w,
if v is outside both cliques and w is outside T, then w lies in K. -/
structure Marked (G : Graph V) where
  K : V → Prop
  T : V → Prop
  kExists : ∃ v, K v
  tExists : ∃ v, T v
  kClique : Clique G K
  tClique : Clique G T
  separate : ∀ {a b}, K a → T b → a ≠ b ∧ ¬ G.Adj a b
  turn : ∀ {t v w}, T t → ¬ K v → ¬ T v → ¬ T w → G.Adj t v →
    G.Adj v w → ¬ G.Adj t w → t ≠ w → K w

/-- Adjacency in a pentagon. -/
def side (i j : Fin 5) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
    (i.val = 0 ∧ j.val = 4) ∨ (j.val = 0 ∧ i.val = 4)

instance (i j : Fin 5) : Decidable (side i j) := by unfold side; infer_instance

def pentagon : Graph (Fin 5) where
  Adj := side
  sym := by intro i j h; unfold side at *; omega
  loopless := by intro i; unfold side; omega

def leftPair (i : Fin 5) := i = 0 ∨ i = 1

instance (i : Fin 5) : Decidable (leftPair i) := by unfold leftPair; infer_instance

def baseMarks : Marked pentagon where
  K := leftPair
  T := fun i => i = 3
  kExists := ⟨0, .inl rfl⟩
  tExists := ⟨3, rfl⟩
  kClique := by
    change ∀ ⦃i j : Fin 5⦄, leftPair i → leftPair j → i ≠ j → side i j
    decide +kernel
  tClique := by intro i j a b ne; exact False.elim (ne (a.trans b.symm))
  separate := by
    change ∀ ⦃i j : Fin 5⦄, leftPair i → j = 3 → i ≠ j ∧ ¬ side i j
    decide +kernel
  turn := by
    change ∀ ⦃t v w : Fin 5⦄, t = 3 → ¬ leftPair v → v ≠ 3 → w ≠ 3 →
      side t v → side v w → ¬ side t w → t ≠ w → leftPair w
    decide +kernel

/-- The cyclic ordering, ignoring indices outside the first five. -/
def roundFive (i : ℕ) : Fin 5 := ⟨i % 5, Nat.mod_lt _ (by decide)⟩

theorem baseHole : Hole pentagon 5 roundFive := by
  refine ⟨by decide, ?_, ?_⟩
  · intro i j hi hj e
    simpa [roundFive, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using congrArg Fin.val e
  · intro i j hi hj
    change side (roundFive i) (roundFive j) ↔ _
    simp only [side, roundFive, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
    omega

theorem pentagonFive : FiveHoled pentagon := by
  intro n x h
  have inj : Function.Injective (fun i : Fin n => x i.val) := by
    intro i j e
    exact Fin.ext (h.unique i.isLt j.isLt e)
  have bound : n ≤ 5 := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj
  have size := h.size
  by_contra ne
  have eq : n = 4 := by omega
  subst n
  have noFour : ∀ a b c d : Fin 5, a ≠ c → b ≠ d → side a b →
      side b c → side c d → side a d → False := by decide +kernel
  exact noFour (x 0) (x 1) (x 2) (x 3)
    (h.distinct (by decide) (by decide) (by decide))
    (h.distinct (by decide) (by decide) (by decide))
    h.first (h.next (by decide)) (h.next (by decide)) h.ends

theorem hitsLeft : ChordalAfter pentagon leftPair := by
  intro n x h
  have eq := pentagonFive n x h
  subst n
  have inj : Function.Injective (fun i : Fin 5 => x i.val) := by
    intro i j e
    exact Fin.ext (h.unique i.isLt j.isLt e)
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective inj 0
  exact ⟨i.val, i.isLt, .inl hi⟩

set_option synthInstance.maxSize 512 in
theorem pentagonCuts : NoCliqueCutset pentagon := by
  intro C cl f hf a b ha hb
  by_cases e : a = b
  · rw [e]
  by_cases ab : side a b
  · exact hf ha hb ab
  have routes : ∀ a b : Fin 5, a ≠ b → ¬ side a b →
      ∃ z u v : Fin 5, side a z ∧ side z b ∧ side a u ∧ side u v ∧ side v b ∧
        z ≠ u ∧ z ≠ v ∧ ¬ side z u ∧ ¬ side z v := by decide +kernel
  obtain ⟨z, u, v, az, zb, au, uv, vb, zu, zv, nu, nv⟩ := routes a b e ab
  by_cases hz : C z
  · have hu : ¬ C u := fun h => nu (cl hz h zu)
    have hv : ¬ C v := fun h => nv (cl hz h zv)
    exact (hf ha hu au).trans ((hf hu hv uv).trans (hf hv hb vb))
  · exact (hf ha hz az).trans (hf hz hb zb)

def basePacking : Packing pentagon 1 where
  cycle := fun _ => roundFive
  hole := fun _ => baseHole
  apart := by intro i j ne; exact False.elim (ne (Subsingleton.elim _ _))

theorem baseDeletes : Deletes pentagon 1 :=
  ⟨fun _ => leftPair, fun _ => baseMarks.kClique, by
    intro n x h
    obtain ⟨i, hi, hit⟩ := hitsLeft n x h
    exact ⟨i, hi, 0, hit⟩⟩

/-- Each extension adds a pentagon and the vertices p, q and r. -/
inductive Tip (V : Type)
  | old (v : V)
  | pet (i : Fin 5)
  | p | q | r
  deriving Fintype

open Tip

theorem card_tip [Fintype V] : Fintype.card (Tip V) = Fintype.card V + 8 := by
  rw [← Fintype.card_congr (Tip.proxyTypeEquiv V)]
  simp

namespace Marked

variable (M : Marked G)

/-- Adjacencies of the graph after a step. Old edges stay unchanged.
The new pentagon has no edges to the old graph. -/
def relation : Tip V → Tip V → Prop
  | old v, old w => G.Adj v w
  | pet i, pet j => side i j
  | p, old v | old v, p => M.K v
  | q, old _ | old _, q => True
  | r, old v | old v, r => M.T v
  | p, pet i | pet i, p | r, pet i | pet i, r => leftPair i
  | q, pet i | pet i, q => ¬ leftPair i
  | p, r | r, p => True
  | _, _ => False

def grow : Graph (Tip V) where
  Adj := M.relation
  sym := by
    intro a b h
    cases a <;> cases b <;> simp only [relation] at * <;> try exact h
    · exact G.sym h
    · exact pentagon.sym h
  loopless := by
    intro a
    cases a <;> simp only [relation]
    · exact G.loopless _
    · exact pentagon.loopless _
    all_goals exact not_false

theorem old_adj (a b : V) : M.grow.Adj (old a) (old b) ↔ G.Adj a b := Iff.rfl

theorem pet_adj (i j : Fin 5) : M.grow.Adj (pet i) (pet j) ↔ side i j := Iff.rfl

end Marked

def Hub (a : Tip V) : Prop := a = p ∨ a = pet 0 ∨ a = pet 1

def nextK (a : Tip V) : Prop := Hub a ∨ a = r

def nextT (a : Tip V) : Prop := a = q ∨ a = pet 3

def Lift (C : V → Prop) (a : Tip V) : Prop := ∃ v, a = old v ∧ C v

namespace Marked

variable (M : Marked G)

theorem left_k {i : Fin 5} (hi : leftPair i) : nextK (pet i : Tip V) := by
  rcases hi with e | e
  · exact .inl (.inr (.inl (congrArg pet e)))
  · exact .inl (.inr (.inr (congrArg pet e)))

theorem k_clique : Clique M.grow nextK := by
  intro a b ha hb ne
  rcases ha with (rfl | rfl | rfl) | rfl <;>
    rcases hb with (rfl | rfl | rfl) | rfl <;>
    simp [grow, relation, side, leftPair] at ne ⊢

theorem t_clique : Clique M.grow nextT := by
  intro a b ha hb ne
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp [grow, relation, leftPair] at ne ⊢

theorem separate_next {a b : Tip V} (ha : nextK a) (hb : nextT b) :
    a ≠ b ∧ ¬ M.grow.Adj a b := by
  rcases ha with (rfl | rfl | rfl) | rfl <;> rcases hb with rfl | rfl <;>
    simp [grow, relation, side, leftPair]

theorem sees_q {v : Tip V} (hk : ¬ nextK v) (ne : v ≠ q) :
    M.grow.Adj q v := by
  cases v with
  | old => trivial
  | pet i => exact fun h => hk (left_k h)
  | p => exact False.elim (hk (.inl (.inl rfl)))
  | q => exact False.elim (ne rfl)
  | r => exact False.elim (hk (.inr rfl))

/-- The two remaining pentagon vertices are isolated outside the new
marked sets. Every other remaining vertex sees q. -/
theorem next_turn {t v w : Tip V} (ht : nextT t) (hv : ¬ nextK v) (tv : ¬ nextT v)
    (tw : ¬ nextT w) (a : M.grow.Adj t v) (b : M.grow.Adj v w)
    (c : ¬ M.grow.Adj t w) (ne : t ≠ w) : nextK w := by
  rcases ht with rfl | rfl
  · by_contra hw
    exact c (M.sees_q hw ne.symm)
  · have vb : ∃ i : Fin 5, v = pet i ∧ side 3 i := by
      cases v with
      | pet i => exact ⟨i, rfl, a⟩
      | old => exact False.elim a
      | p | r => simp [grow, relation, leftPair] at a
      | q => exact False.elim (tv (.inl rfl))
    obtain ⟨i, rfl, hi⟩ := vb
    cases w with
    | old => exact False.elim b
    | q => exact False.elim (tw (.inl rfl))
    | p => exact .inl (.inl rfl)
    | r => exact .inr rfl
    | pet j =>
      have localStep : ∀ i j : Fin 5, side 3 i → side i j → j = 3 ∨ leftPair j :=
        by decide +kernel
      rcases localStep i j hi b with eq | h
      · exact False.elim (tw (.inr (congrArg pet eq)))
      · exact left_k h

def marks : Marked M.grow where
  K := nextK
  T := nextT
  kExists := ⟨p, .inl (.inl rfl)⟩
  tExists := ⟨q, .inl rfl⟩
  kClique := M.k_clique
  tClique := M.t_clique
  separate := M.separate_next
  turn := M.next_turn

/-- After deleting a clique there is a survivor in K or T, and at least
one of vertices 2 and 4 survives in the new pentagon. If q is deleted,
both p and r and their common neighbour 0 survive. -/
theorem grow_cuts (cuts : NoCliqueCutset G) : NoCliqueCutset M.grow := by
  intro C cl f hf
  obtain ⟨a, ka⟩ := M.kExists
  obtain ⟨b, tb⟩ := M.tExists
  have pick : ∃ v, ¬ C (old v) ∧ (M.K v ∨ M.T v) := by
    by_cases ca : C (old a)
    · refine ⟨b, ?_, .inr tb⟩
      intro cb
      exact (M.separate ka tb).2 (cl ca cb (fun e => (M.separate ka tb).1 (old.inj e)))
    · exact ⟨a, ca, .inl ka⟩
  obtain ⟨v, cv, hv⟩ := pick
  have pair : ∃ j : Fin 5, ¬ C (pet j) ∧ ¬ leftPair j := by
    by_cases c2 : C (pet 2)
    · refine ⟨4, ?_, by decide⟩
      intro c4
      exact (show ¬ side 2 4 by decide) (cl c2 c4 (by simp))
    · exact ⟨2, c2, by decide⟩
  obtain ⟨j, cj, hj⟩ := pair
  have sameOld : ∀ u, ¬ C (old u) → (f (old u) ↔ f (old v)) := by
    have hc : Clique G (fun u => C (old u)) := by
      intro u w cu cw ne
      exact cl cu cw (fun e => ne (old.inj e))
    have stable : ConstantOnEdges G (fun u => C (old u)) (fun u => f (old u)) :=
      fun ha hb e => hf ha hb e
    exact fun u hu => cuts _ hc _ stable u v hu cv
  have samePet : ∀ i, ¬ C (pet i) → (f (pet i) ↔ f (pet j)) := by
    have hc : Clique pentagon (fun i => C (pet i)) := by
      intro i l ci cl' ne
      exact cl ci cl' (fun e => ne (pet.inj e))
    have stable : ConstantOnEdges pentagon (fun i => C (pet i)) (fun i => f (pet i)) :=
      fun ha hb e => hf ha hb e
    exact fun i hi => pentagonCuts _ hc _ stable i j hi cj
  have bridge : f (old v) ↔ f (pet j) := by
    by_cases cq : C q
    · have hp : ¬ C p := fun cp => cl cq cp (by simp)
      have hr : ¬ C r := fun cr => cl cq cr (by simp)
      have c0 : ¬ C (pet 0) := fun c => (cl cq c (by simp)) (show leftPair 0 from .inl rfl)
      have h0 := samePet 0 c0
      rcases hv with kv | tv
      · exact (hf cv hp kv).trans ((hf hp c0 (show leftPair 0 from .inl rfl)).trans h0)
      · exact (hf cv hr tv).trans ((hf hr c0 (show leftPair 0 from .inl rfl)).trans h0)
    · exact (hf cv cq trivial).trans (hf cq cj hj)
  have both : ∀ u : Tip V, ¬ C u → (f u ↔ f (old v)) := by
    intro u hu
    cases u with
    | old z => exact sameOld z hu
    | pet i => exact (samePet i hu).trans bridge.symm
    | q => exact hf hu cv trivial
    | p =>
      by_cases c0 : C (pet 0)
      · have ca : ¬ C (old a) := fun ca => cl c0 ca (by simp)
        exact (hf hu ca ka).trans (sameOld a ca)
      · exact (hf hu c0 (show leftPair 0 from .inl rfl)).trans ((samePet 0 c0).trans bridge.symm)
    | r =>
      by_cases c0 : C (pet 0)
      · have cb : ¬ C (old b) := fun cb => cl c0 cb (by simp)
        exact (hf hu cb tb).trans (sameOld b cb)
      · exact (hf hu c0 (show leftPair 0 from .inl rfl)).trans ((samePet 0 c0).trans bridge.symm)
  exact fun u w hu hw => (both u hu).trans (both w hw).symm

end Marked

theorem Hole.map {H : Graph W} (h : Hole G n x) (f : V → W)
    (inj : Function.Injective f) (iso : ∀ a b, H.Adj (f a) (f b) ↔ G.Adj a b) :
    Hole H n (fun i => f (x i)) :=
  ⟨h.size, fun hi hj e => h.unique hi hj (inj e),
    fun hi hj => (iso _ _).trans (h.edge hi hj)⟩

theorem Hole.pull {H : Graph W} {y : ℕ → W} (h : Hole H n y) (f : V → W)
    (iso : ∀ a b, H.Adj (f a) (f b) ↔ G.Adj a b)
    (range : ∀ i < n, ∃ a, y i = f a) :
    ∃ z, Hole G n z ∧ ∀ i < n, y i = f (z i) := by
  obtain ⟨a, _⟩ := range 0 (by have := h.size; omega)
  have pick : ∀ i, ∃ v, i < n → y i = f v := by
    intro i
    by_cases hi : i < n
    · obtain ⟨v, e⟩ := range i hi
      exact ⟨v, fun _ => e⟩
    · exact ⟨a, fun e => False.elim (hi e)⟩
  obtain ⟨z, hz⟩ := Classical.axiomOfChoice pick
  refine ⟨z, ⟨h.size, ?_, ?_⟩, hz⟩
  · intro i j hi hj eq
    exact h.unique hi hj (by rw [hz i hi, hz j hj, eq])
  · intro i j hi hj
    rw [← iso, ← hz i hi, ← hz j hj]
    exact h.edge hi hj

namespace Marked

variable (M : Marked G)

/-- Prepend the fresh pentagon, lifting the earlier packing unchanged. -/
def pack (P : Packing G k) : Packing M.grow (k+1) where
  cycle := Fin.cases (fun i => pet (roundFive i)) (fun a i => old (P.cycle a i))
  hole := by
    intro i
    cases i using Fin.cases with
    | zero => exact baseHole.map pet (fun _ _ h => pet.inj h) M.pet_adj
    | succ i => exact (P.hole i).map old (fun _ _ h => old.inj h) M.old_adj
  apart := by
    intro i j ne a b ha hb
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact False.elim (ne rfl)
    · exact ⟨by simp, not_false⟩
    · exact ⟨by simp, not_false⟩
    · obtain ⟨distinct, missing⟩ := P.apart (fun e => ne (congrArg Fin.succ e)) ha hb
      exact ⟨fun e => distinct (old.inj e), missing⟩

/-- Without p, q and r a path stays entirely on one side. -/
theorem one_side {y : ℕ → Tip V} (h : Hole M.grow n y) {a b : ℕ} (le : a ≤ b) (hb : b < n)
    (plain : ∀ i, a ≤ i → i ≤ b → y i ≠ p ∧ y i ≠ q ∧ y i ≠ r) :
    (∀ i, a ≤ i → i ≤ b → ∃ v, y i = old v) ∨
    (∀ i, a ≤ i → i ≤ b → ∃ j, y i = pet j) := by
  have move : ∀ (P : Tip V → Prop), P (y a) →
      (∀ i, a ≤ i → i < b → P (y i) → P (y (i+1))) →
      ∀ i, a ≤ i → i ≤ b → P (y i) := by
    intro P init step i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => init
    | succ i hi ih => exact fun h' => step i hi (by omega) (ih (by omega))
  obtain ⟨na, nb, nc⟩ := plain a le_rfl le
  cases eq : y a with
  | old v =>
    left
    refine move (fun z => ∃ w, z = old w) ⟨v, eq⟩ ?_
    intro i lo hi cur
    obtain ⟨w, hw⟩ := cur
    obtain ⟨np, nq, nr⟩ := plain (i+1) (by omega) (by omega)
    have edge := h.next (i := i) (by omega)
    rw [hw] at edge
    cases e : y (i+1) with
    | old z => exact ⟨z, rfl⟩
    | pet => rw [e] at edge; exact False.elim edge
    | p => exact False.elim (np e)
    | q => exact False.elim (nq e)
    | r => exact False.elim (nr e)
  | pet v =>
    right
    refine move (fun z => ∃ w, z = pet w) ⟨v, eq⟩ ?_
    intro i lo hi cur
    obtain ⟨w, hw⟩ := cur
    obtain ⟨np, nq, nr⟩ := plain (i+1) (by omega) (by omega)
    have edge := h.next (i := i) (by omega)
    rw [hw] at edge
    cases e : y (i+1) with
    | pet z => exact ⟨z, rfl⟩
    | old => rw [e] at edge; exact False.elim edge
    | p => exact False.elim (np e)
    | q => exact False.elim (nq e)
    | r => exact False.elim (nr e)
  | p => exact False.elim (na eq)
  | q => exact False.elim (nb eq)
  | r => exact False.elim (nc eq)

theorem inside {y : ℕ → Tip V} (h : Hole M.grow n y)
    (plain : ∀ i < n, y i ≠ p ∧ y i ≠ q ∧ y i ≠ r) :
    (∃ z, Hole G n z ∧ ∀ i < n, y i = old (z i)) ∨
    (∃ z, Hole pentagon n z ∧ ∀ i < n, y i = pet (z i)) := by
  have := h.size
  rcases M.one_side h (a := 0) (b := n-1) (by omega) (by omega)
    (fun i _ hi => plain i (by omega)) with left | right
  · exact .inl (h.pull old M.old_adj (fun i hi => left i (by omega) (by omega)))
  · exact .inr (h.pull pet M.pet_adj (fun i hi => right i (by omega) (by omega)))

theorem lift_clique {C : V → Prop} (hc : Clique G C) : Clique M.grow (Lift C) := by
  rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩ ne
  exact hc ha hb (fun e => ne (congrArg old e))

/-- If a hole survives deleting the new marked clique then it avoids q,
since q is universal in the remaining graph. Its vertices must lie
entirely in the old graph or entirely in the new pentagon. -/
theorem grow_deletes (prev : Deletes G k) : Deletes M.grow (k+1) := by
  obtain ⟨C, cl, del⟩ := prev
  let B : Fin (k+1) → Tip V → Prop := Fin.cases nextK (fun i => Lift (C i))
  refine ⟨B, ?_, ?_⟩
  · intro j
    cases j using Fin.cases with
    | zero => exact M.k_clique
    | succ i => exact M.lift_clique (cl i)
  intro n y h
  have hn := h.size
  by_contra miss
  have survives : ∀ i < n, ¬ nextK (y i) := fun i hi e => miss ⟨i, hi, 0, e⟩
  have plain : ∀ i < n, y i ≠ p ∧ y i ≠ q ∧ y i ≠ r := by
    intro i hi
    have hk := survives i hi
    refine ⟨fun e => hk (.inl (.inl e)), ?_, fun e => hk (.inr e)⟩
    intro e
    obtain ⟨z, hz, start, range⟩ := h.atVertex hi
    rw [e] at start
    obtain ⟨j, hj, hj'⟩ := range 2 (by omega)
    have z2 : z 2 ≠ q := by
      rw [← start]
      exact hz.distinct (by omega) (by omega) (by decide)
    have edge := M.sees_q (v := z 2) (by rw [hj']; exact survives j hj) z2
    rw [← start] at edge
    exact hz.noSkip (by omega) (by omega) (by omega) edge
  rcases M.inside h plain with ⟨z, hz, eq⟩ | ⟨z, hz, eq⟩
  · obtain ⟨i, hi, j, hit⟩ := del n z hz
    exact miss ⟨i, hi, j.succ, z i, eq i hi, hit⟩
  · obtain ⟨i, hi, hit⟩ := hitsLeft n z hz
    apply survives i hi
    rw [eq i hi]
    exact left_k hit

variable {y : ℕ → Tip V}

/-- With q and r absent, deleting p from a hole through p would leave a
path whose two ends belong to the same clique. -/
theorem no_p (h : Hole M.grow n y) (start : y 0 = p)
    (nq : ∀ i < n, y i ≠ q) (nr : ∀ i < n, y i ≠ r) : False := by
  have hn := h.size
  have plain : ∀ i, 1 ≤ i → i ≤ n-1 → y i ≠ p ∧ y i ≠ q ∧ y i ≠ r := by
    intro i hi le
    refine ⟨?_, nq i (by omega), nr i (by omega)⟩
    rw [← start]
    exact h.distinct (by omega) (by omega) (by omega)
  have f := h.first
  have l := h.ends
  rw [start] at f l
  have ne := h.distinct (i := 1) (j := n-1) (by omega) (by omega) (by omega)
  apply h.across
  rcases M.one_side h (a := 1) (b := n-1) (by omega) (by omega) plain with oldSide | newSide
  · obtain ⟨a, ha⟩ := oldSide 1 le_rfl (by omega)
    obtain ⟨b, hb⟩ := oldSide (n-1) (by omega) le_rfl
    rw [ha] at f
    rw [hb] at l
    rw [ha, hb] at ne ⊢
    exact M.kClique f l (fun e => ne (congrArg old e))
  · obtain ⟨i, hi⟩ := newSide 1 le_rfl (by omega)
    obtain ⟨j, hj⟩ := newSide (n-1) (by omega) le_rfl
    rw [hi] at f
    rw [hj] at l
    rw [hi, hj] at ne ⊢
    exact baseMarks.kClique f l (fun e => ne (congrArg pet e))

theorem common_p {v : Tip V} (a : M.grow.Adj q v) (b : M.grow.Adj p v) :
    Lift M.K v := by
  cases v with
  | old w => exact ⟨w, rfl, b⟩
  | pet => exact False.elim (a b)
  | p | q | r => exact False.elim a

theorem common_pet {i : Fin 5} {v : Tip V} (a : M.grow.Adj q v)
    (b : M.grow.Adj (pet i) v) : ∃ j, v = pet j ∧ ¬ leftPair j ∧ side i j := by
  cases v with
  | old => exact False.elim b
  | pet j => exact ⟨j, rfl, a, b⟩
  | p | q | r => exact False.elim a

theorem common_pair {i : Fin 5} (hi : leftPair i) {v w : Tip V}
    (a : M.grow.Adj q v) (b : M.grow.Adj (pet i) v) (c : M.grow.Adj q w)
    (d : M.grow.Adj (pet i) w) : v = w := by
  obtain ⟨j, rfl, hj, ij⟩ := M.common_pet a b
  obtain ⟨l, rfl, hl, il⟩ := M.common_pet c d
  have onlyOne : ∀ i j l : Fin 5, leftPair i → ¬ leftPair j → side i j →
      ¬ leftPair l → side i l → j = l := by decide +kernel
  exact congrArg pet (onlyOne i j l hi hj ij hl il)

/-- The only possible internal vertices of a path closing through q
are in the clique nextK. One internal vertex would give a chord or a
repeat, and three would give a chord. -/
theorem via_q (h : Hole M.grow n y) (start : y 0 = q)
    (nr : ∀ i < n, y i ≠ r) : n = 5 := by
  have hn := h.size
  have middle : ∀ i, 2 ≤ i → i + 1 < n → nextK (y i) := by
    intro i lo hi
    have ne : y i ≠ q := by
      rw [← start]
      exact h.distinct (by omega) (by omega) (by omega)
    by_contra hk
    have edge := M.sees_q hk ne
    rw [← start] at edge
    exact h.noSkip (by omega) (by omega) (by omega) edge
  have m2 := middle 2 (by omega) (by omega)
  by_cases big : 5 < n
  · have chord := M.k_clique m2 (middle (n-2) (by omega) (by omega))
      (h.distinct (by omega) (by omega) (by omega))
    exact False.elim (h.noSkip (by omega) (by omega) (by omega) chord)
  by_cases small : n = 4
  · subst n
    have f := h.first
    have l : M.grow.Adj (y 0) (y 3) := h.ends
    have b := M.grow.sym (h.next (i := 1) (by decide))
    have d := h.next (i := 2) (by decide)
    have ne := h.distinct (i := 1) (j := 3) (by decide) (by decide) (by decide)
    rw [start] at f l
    rcases m2 with (eq | eq | eq) | eq
    · rw [eq] at b d
      exact False.elim (h.across (M.lift_clique M.kClique
        (M.common_p f b) (M.common_p l d) ne))
    · rw [eq] at b d
      exact False.elim (ne (M.common_pair (.inl rfl) f b l d))
    · rw [eq] at b d
      exact False.elim (ne (M.common_pair (.inr rfl) f b l d))
    · exact False.elim (nr 2 (by decide) eq)
  · omega

theorem r_neighbour {v : Tip V} (h : M.grow.Adj r v) : Lift M.T v ∨ Hub v := by
  cases v with
  | old w => exact .inl ⟨w, rfl, h⟩
  | pet i =>
    right
    rcases (show leftPair i from h) with e | e
    · exact .inr (.inl (congrArg pet e))
    · exact .inr (.inr (congrArg pet e))
  | p => exact .inr (.inl rfl)
  | q | r => exact False.elim h

theorem q_misses_hub {v : Tip V} (h : Hub v) : ¬ M.grow.Adj q v :=
  fun e => (M.separate_next (.inl h) (.inl rfl)).2 (M.grow.sym e)

/-- If q occurs immediately after the old neighbour of r, the vertex after
q cannot be the last one. Any further interior vertex would give a chord
to q or to r. -/
theorem r_then_q (h : Hole M.grow n y) (start : y 0 = r)
    (last : Hub (y (n-1))) (hq : y 2 = q) : n = 5 := by
  have hn := h.size
  have lo : 5 ≤ n := by
    by_contra few
    have e := h.next (i := 2) (by omega)
    rw [hq, show 2 + 1 = n - 1 by omega] at e
    exact M.q_misses_hub last e
  by_contra ne
  have out : ¬ nextK (y 4) := by
    intro k4
    have chord := M.k_clique (.inr start) k4
      (h.distinct (by omega) (by omega) (by omega))
    exact h.noSkip (by omega) (by omega) (by omega) chord
  have nq : y 4 ≠ q := by
    rw [← hq]
    exact h.distinct (by omega) (by omega) (by omega)
  have chord := M.sees_q out nq
  rw [← hq] at chord
  exact h.noSkip (by omega) (by omega) (by omega) chord

/-- Without q the path has to return through p. The marked-clique condition
in the old graph forces its third vertex to see p. -/
theorem r_without_q (h : Hole M.grow n y) (start : y 0 = r) {t : V}
    (first : y 1 = old t) (ht : M.T t) (last : Hub (y (n-1))) (hq : y 2 ≠ q) :
    n = 5 := by
  have hn := h.size
  have outside : ∀ i, 2 ≤ i → i ≤ n-2 → ¬ M.grow.Adj r (y i) := by
    intro i lo hi
    rw [← start]
    exact h.noSkip (by omega) (by omega) (by omega)
  have plain : ∀ i, 1 ≤ i → i ≤ n-2 → y i ≠ p ∧ y i ≠ q ∧ y i ≠ r := by
    intro i lo hi
    by_cases one : i = 1
    · simp [one, first]
    refine ⟨?_, ?_, ?_⟩
    · intro e
      have m := outside i (by omega) hi
      rw [e] at m
      exact m trivial
    · by_cases two : i = 2
      · exact two.symm ▸ hq
      intro e
      have miss := h.noSkip (i := 1) (j := i) (by omega) (by omega) (by omega)
      rw [first, e] at miss
      exact miss trivial
    · rw [← start]
      exact h.distinct (by omega) (by omega) (by omega)
  have oldPath : ∀ i, 1 ≤ i → i ≤ n-2 → ∃ w, y i = old w := by
    rcases M.one_side h (a := 1) (b := n-2) (by omega) (by omega) plain with l | s
    · exact l
    · obtain ⟨i, hi⟩ := s 1 le_rfl (by omega)
      rw [first] at hi
      contradiction
  have back : y (n-1) = p := by
    obtain ⟨w, hw⟩ := oldPath (n-2) (by omega) le_rfl
    have e := h.next (i := n-2) (by omega)
    rw [hw, show n-2+1 = n-1 by omega] at e
    rcases last with last | last | last
    · exact last
    · rw [last] at e
      exact False.elim e
    · rw [last] at e
      exact False.elim e
  obtain ⟨v, hv⟩ := oldPath 2 (by omega) (by omega)
  have tv := h.next (i := 1) (by omega)
  rw [first, show 1+1 = (2 : ℕ) by rfl, hv] at tv
  have nk : ¬ M.K v := fun kv => (M.separate kv ht).2 (G.sym tv)
  have lo : 5 ≤ n := by
    by_contra few
    have e := h.next (i := 2) (by omega)
    rw [hv, show 2+1 = n-1 by omega, back] at e
    exact nk e
  by_contra ne
  obtain ⟨w, hw⟩ := oldPath 3 (by omega) (by omega)
  have nv := outside 2 (by omega) (by omega)
  have nw := outside 3 (by omega) (by omega)
  have vw := h.next (i := 2) (by omega)
  have tw := h.noSkip (i := 1) (j := 3) (by omega) (by omega) (by omega)
  have diff := h.distinct (i := 1) (j := 3) (by omega) (by omega) (by omega)
  rw [hv] at nv
  rw [hw] at nw
  rw [hv, show 2+1 = (3 : ℕ) by rfl, hw] at vw
  rw [first, hw] at tw diff
  have kw := M.turn ht nk nv nw tv vw tw (fun e => diff (congrArg old e))
  have miss := h.noSkip (i := 3) (j := n-1) (by omega) (by omega) (by omega)
  rw [hw, back] at miss
  exact miss kw

theorem r_forward (h : Hole M.grow n y) (start : y 0 = r)
    (f : Lift M.T (y 1)) (l : Hub (y (n-1))) : n = 5 := by
  obtain ⟨t, first, ht⟩ := f
  by_cases hq : y 2 = q
  · exact M.r_then_q h start l hq
  · exact M.r_without_q h start first ht l hq

theorem via_r (h : Hole M.grow n y) (start : y 0 = r) : n = 5 := by
  have hn := h.size
  have f := h.first
  have l := h.ends
  rw [start] at f l
  have ne := h.distinct (i := 1) (j := n-1) (by omega) (by omega) (by omega)
  rcases M.r_neighbour f with a | a <;> rcases M.r_neighbour l with b | b
  · exact False.elim (h.across (M.lift_clique M.tClique a b ne))
  · exact M.r_forward h start a b
  · apply M.r_forward h.reverse
    · exact start
    · simpa using b
    · simp only [show n - 1 ≠ 0 by omega, ↓reduceIte, show n - (n-1) = 1 by omega]
      exact a
  · exact False.elim (h.across (M.k_clique (.inl a) (.inl b) ne))

end Marked

/-- Classify a hole by the last of the three new vertices that occurs on it.
The other holes lie on one of the two original sides. -/
theorem Marked.grow_five (M : Marked G) (five : FiveHoled G) : FiveHoled M.grow := by
  intro n x h
  by_cases hr : ∃ i < n, x i = r
  · obtain ⟨i, hi, e⟩ := hr
    obtain ⟨y, hy, start, _⟩ := h.atVertex hi
    exact M.via_r hy (start.trans e)
  by_cases hq : ∃ i < n, x i = q
  · obtain ⟨i, hi, e⟩ := hq
    obtain ⟨y, hy, start, range⟩ := h.atVertex hi
    apply M.via_q hy (start.trans e)
    intro j hj eq
    obtain ⟨l, hl, left⟩ := range j hj
    exact hr ⟨l, hl, left.symm.trans eq⟩
  have hp : ∀ i < n, x i ≠ p := by
    intro i hi e
    obtain ⟨y, hy, start, range⟩ := h.atVertex hi
    apply M.no_p hy (start.trans e)
    · intro j hj eq
      obtain ⟨l, hl, left⟩ := range j hj
      exact hq ⟨l, hl, left.symm.trans eq⟩
    · intro j hj eq
      obtain ⟨l, hl, left⟩ := range j hj
      exact hr ⟨l, hl, left.symm.trans eq⟩
  rcases M.inside h (fun i hi =>
    ⟨hp i hi, fun e => hq ⟨i, hi, e⟩, fun e => hr ⟨i, hi, e⟩⟩)
    with ⟨z, hz, _⟩ | ⟨z, hz, _⟩
  · exact five n z hz
  · exact pentagonFive n z hz

/-! ## Tree decompositions

Build a finite tree by attaching one leaf at a time. The head of the list
is the newest leaf. Its intersection with the union of the earlier bags
must be contained in the chosen parent. This is the running intersection
condition: each vertex extends its subtree at a neighbour already containing
it, or starts a singleton subtree. Conversely, removing any leaf of a
finite tree decomposition satisfies this rule, since every path from the
leaf into the remaining tree starts through its parent.
-/

inductive BagTree : List (V → Prop) → Prop
  | one (B) : BagTree [B]
  | leaf {L B P} (tree : BagTree L) (parent : P ∈ L)
      (overlap : ∀ v, B v → (∃ A ∈ L, A v) → P v) : BagTree (B :: L)

def Close (G : Graph V) (x y : V) := x = y ∨ G.Adj x y

/-- Equal endpoints impose vertex coverage as well as edge coverage. -/
structure Decomposition (G : Graph V) (L : List (V → Prop)) : Prop where
  tree : BagTree L
  cover : ∀ {a b}, Close G a b → ∃ B ∈ L, B a ∧ B b

/-- No three distinct, pairwise nonadjacent vertices lie in B. -/
def Small (G : Graph V) (B : V → Prop) : Prop :=
  ∀ {a b c}, B a → B b → B c → Close G a b ∨ Close G a c ∨ Close G b c

def TreeIndependenceTwo (G : Graph V) : Prop :=
  (∃ L, Decomposition G L ∧ ∀ B ∈ L, Small G B) ∧
  ¬ ∃ L, Decomposition G L ∧ ∀ B ∈ L, Clique G B

theorem Close.flip {a b : V} (h : Close G a b) : Close G b a :=
  h.elim (fun eq => .inl eq.symm) (fun e => .inr (G.sym e))

theorem Clique.close {B : V → Prop} (h : Clique G B) {a b : V} (ha : B a) (hb : B b) :
    Close G a b := by
  by_cases e : a = b
  · exact .inl e
  · exact .inr (h ha hb e)

theorem two_cliques {A B : V → Prop} (ha : Clique G A) (hb : Clique G B) :
    Small G (fun v => A v ∨ B v) := by
  intro a b c x y z
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z
  · exact .inl (ha.close x y)
  · exact .inl (ha.close x y)
  · exact .inr (.inl (ha.close x z))
  · exact .inr (.inr (hb.close y z))
  · exact .inr (.inr (ha.close y z))
  · exact .inr (.inl (hb.close x z))
  · exact .inl (hb.close x y)
  · exact .inl (hb.close x y)

def CoversRing (x : ℕ → V) (L : List (V → Prop)) : Prop :=
  ∀ i j : Fin 5, side i j → ∃ B ∈ L, B (x i.val) ∧ B (x j.val)

theorem Hole.ringEdge (h : Hole G 5 x) (i j : Fin 5) :
    G.Adj (x i.val) (x j.val) ↔ side i j := by
  rw [h.edge i.isLt j.isLt]
  unfold side
  omega

/-- A vertex occurring only in a single bag forces both its cycle neighbours
into that bag. Their nonadjacency prevents that bag from being a clique. -/
theorem Hole.noLoneBag (h : Hole G 5 x) (i : Fin 5) (B : V → Prop)
    (cl : Clique G B) (hits : ∀ j, side i j → B (x j.val)) : False := by
  have two : ∀ i : Fin 5, ∃ a b : Fin 5, side i a ∧ side i b ∧ a ≠ b ∧ ¬ side a b :=
    by decide +kernel
  obtain ⟨a, b, ia, ib, ne, miss⟩ := two i
  have diff : x a.val ≠ x b.val := fun e => ne (Fin.ext (h.unique a.isLt b.isLt e))
  exact miss ((h.ringEdge a b).mp (cl (hits a ia) (hits b ib) diff))

theorem Hole.noCliqueTree (h : Hole G 5 x) {L : List (V → Prop)} (tree : BagTree L)
    (cl : ∀ B ∈ L, Clique G B) (cover : CoversRing x L) : False := by
  induction tree with
  | one B =>
    apply h.noLoneBag 0 B (cl B (by simp))
    intro j e
    obtain ⟨A, ha, _, hit⟩ := cover 0 j e
    have eq := List.mem_singleton.mp ha
    exact eq ▸ hit
  | @leaf L B P _ hp overlap ih =>
    have rest : ∀ i : Fin 5, ∃ A ∈ L, A (x i.val) := by
      intro i
      by_contra absent
      apply h.noLoneBag i B (cl B (by simp))
      intro j e
      obtain ⟨A, ha, hi, hj⟩ := cover i j e
      rcases List.mem_cons.mp ha with eq | ha
      · exact eq ▸ hj
      · exact False.elim (absent ⟨A, ha, hi⟩)
    apply ih (fun A ha => cl A (List.mem_cons_of_mem _ ha))
    intro i j e
    obtain ⟨A, ha, hi, hj⟩ := cover i j e
    rcases List.mem_cons.mp ha with eq | ha
    · subst A
      exact ⟨P, hp, overlap _ hi (rest i), overlap _ hj (rest j)⟩
    · exact ⟨A, ha, hi, hj⟩

theorem Hole.lower_tree (h : Hole G 5 x) :
    ¬ ∃ L, Decomposition G L ∧ ∀ B ∈ L, Clique G B := by
  rintro ⟨L, T, cl⟩
  apply h.noCliqueTree T.tree cl
  exact fun i j e => T.cover (.inr ((h.ringEdge i j).mpr e))

/-- The extra datum needed for the next induction step: one bag contains
both marked cliques. -/
def Prepared (M : Marked G) : Prop :=
  ∃ L, Decomposition G L ∧ (∀ B ∈ L, Small G B) ∧
    ∃ B ∈ L, ∀ v, M.K v ∨ M.T v → B v

theorem small_pentagon : Small pentagon (fun _ => True) := by
  intro i j l _ _ _
  have check : ∀ i j l : Fin 5, (i = j ∨ side i j) ∨
      (i = l ∨ side i l) ∨ (j = l ∨ side j l) := by decide +kernel
  exact check i j l

theorem base_prepared : Prepared baseMarks := by
  let B : Fin 5 → Prop := fun _ => True
  refine ⟨[B], ⟨.one B, ?_⟩, ?_, B, by simp, fun _ _ => trivial⟩
  · exact fun _ => ⟨B, by simp, trivial, trivial⟩
  · intro A ha
    have := List.mem_singleton.mp ha
    subst A
    exact @small_pentagon

def plusQ (B : Tip V → Prop) (u : Tip V) : Prop := u = q ∨ B u

def raiseBag (B : V → Prop) : Tip V → Prop := plusQ (Lift B)

def joint (M : Marked G) : Tip V → Prop :=
  plusQ (fun u => (u = p ∨ Lift M.K u) ∨ (u = r ∨ Lift M.T u))

def markedBag (u : Tip V) : Prop := nextK u ∨ nextT u

/-- We can combine the paper's two leaf bags into a single leaf. Its
pentagon has independence number two, and q misses only an adjacent pair. -/
def endBag : Tip V → Prop := plusQ (fun u => ∃ i, u = pet i)

def bags (M : Marked G) (L : List (V → Prop)) : List (Tip V → Prop) :=
  endBag :: markedBag :: joint M :: L.map raiseBag

theorem BagTree.raiseTree {L : List (V → Prop)} (t : BagTree L) :
    BagTree (L.map raiseBag) := by
  induction t with
  | one B => exact .one _
  | @leaf L B P _ hp overlap ih =>
    refine .leaf ih (List.mem_map.mpr ⟨P, hp, rfl⟩) ?_
    rintro u (e | ⟨v, rfl, hv⟩) ⟨A, ha, hit⟩
    · exact .inl e
    obtain ⟨C, hc, rfl⟩ := List.mem_map.mp ha
    have hcv : C v := by simpa [raiseBag, plusQ, Lift] using hit
    exact .inr ⟨v, rfl, overlap v hv ⟨C, hc, hcv⟩⟩

namespace Marked

variable (M : Marked G)

/-- Adjoining q is safe for any small bag: two vertices both avoiding q
lie in the new K and are therefore equal or adjacent. -/
theorem q_triple (a b : Tip V) :
    Close M.grow q a ∨ Close M.grow q b ∨ Close M.grow a b := by
  have force : ∀ u, ¬ Close M.grow q u → nextK u := by
    intro u hu
    by_contra hk
    exact hu (.inr (M.sees_q hk (fun e => hu (.inl e.symm))))
  by_cases ha : Close M.grow q a
  · exact .inl ha
  by_cases hb : Close M.grow q b
  · exact .inr (.inl hb)
  exact .inr (.inr (Clique.close M.k_clique (force _ ha) (force _ hb)))

theorem add_q {B : Tip V → Prop} (h : Small M.grow B) : Small M.grow (plusQ B) := by
  rintro a b c (rfl | ha) hb hc
  · exact M.q_triple b c
  rcases hb with rfl | hb
  · rcases M.q_triple a c with e | e | e
    · exact .inl e.flip
    · exact .inr (.inr e)
    · exact .inr (.inl e)
  rcases hc with rfl | hc
  · rcases M.q_triple a b with e | e | e
    · exact .inr (.inl e.flip)
    · exact .inr (.inr e.flip)
    · exact .inl e
  exact h ha hb hc

theorem old_close {a b : V} (h : Close G a b) : Close M.grow (old a) (old b) :=
  h.elim (fun e => .inl (congrArg old e)) (fun e => .inr e)

theorem pet_close {i j : Fin 5} (h : Close pentagon i j) :
    Close M.grow (pet i) (pet j) :=
  h.elim (fun e => .inl (congrArg pet e)) (fun e => .inr e)

theorem raise_small {B : V → Prop} (h : Small G B) : Small M.grow (raiseBag B) := by
  apply M.add_q
  rintro _ _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩ ⟨c, rfl, hc⟩
  rcases h ha hb hc with e | e | e
  · exact .inl (M.old_close e)
  · exact .inr (.inl (M.old_close e))
  · exact .inr (.inr (M.old_close e))

theorem end_small : Small M.grow endBag := by
  apply M.add_q
  rintro _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩
  rcases small_pentagon (a := a) (b := b) (c := c) trivial trivial trivial with e | e | e
  · exact .inl (M.pet_close e)
  · exact .inr (.inl (M.pet_close e))
  · exact .inr (.inr (M.pet_close e))

theorem joint_small : Small M.grow (joint M) := by
  apply M.add_q
  apply two_cliques
  · rintro a b (rfl | ⟨u, rfl, hu⟩) (rfl | ⟨v, rfl, hv⟩) ne
    · exact False.elim (ne rfl)
    · exact hv
    · exact hu
    · exact M.kClique hu hv (fun e => ne (congrArg old e))
  · rintro a b (rfl | ⟨u, rfl, hu⟩) (rfl | ⟨v, rfl, hv⟩) ne
    · exact False.elim (ne rfl)
    · exact hv
    · exact hu
    · exact M.tClique hu hv (fun e => ne (congrArg old e))

theorem bags_small {L : List (V → Prop)} (small : ∀ B ∈ L, Small G B) :
    ∀ B ∈ bags M L, Small M.grow B := by
  intro B h
  simp only [bags, List.mem_cons, List.mem_map] at h
  rcases h with rfl | rfl | rfl | ⟨C, hc, rfl⟩
  · exact M.end_small
  · exact two_cliques M.k_clique M.t_clique
  · exact M.joint_small
  · exact M.raise_small (small C hc)

theorem bags_tree {L : List (V → Prop)} (t : BagTree L) {P : V → Prop} (parent : P ∈ L)
    (marks : ∀ v, M.K v ∨ M.T v → P v) : BagTree (bags M L) := by
  have prior : ∀ u, (∃ B ∈ L.map raiseBag, B u) → u = q ∨ ∃ v, u = old v := by
    rintro u ⟨B, hb, hit⟩
    obtain ⟨A, _, rfl⟩ := List.mem_map.mp hb
    rcases hit with e | ⟨v, eq, _⟩
    · exact .inl e
    · exact .inr ⟨v, eq⟩
  have join : BagTree (joint M :: L.map raiseBag) := by
    apply BagTree.leaf t.raiseTree (List.mem_map.mpr ⟨P, parent, rfl⟩)
    intro u hu h
    rcases prior u h with rfl | ⟨v, rfl⟩
    · exact .inl rfl
    · have hkt : M.K v ∨ M.T v := by simpa [joint, plusQ, Lift] using hu
      exact .inr ⟨v, rfl, marks v hkt⟩
  have mid : BagTree (markedBag :: joint M :: L.map raiseBag) := by
    apply BagTree.leaf join (List.mem_cons_self ..)
    rintro u hu ⟨B, hb, hit⟩
    rcases List.mem_cons.mp hb with rfl | rest
    · exact hit
    rcases prior u ⟨B, rest, hit⟩ with rfl | ⟨v, rfl⟩
    · exact .inl rfl
    · simp [markedBag, nextK, nextT, Hub] at hu
  apply BagTree.leaf mid (List.mem_cons_self ..)
  rintro u (rfl | ⟨i, rfl⟩) ⟨B, hb, hit⟩
  · exact .inr (.inl rfl)
  rcases List.mem_cons.mp hb with rfl | tail
  · exact hit
  rcases List.mem_cons.mp tail with rfl | rest
  · simp [joint, plusQ, Lift] at hit
  have := prior (pet i) ⟨B, rest, hit⟩
  simp at this

end Marked

def Together (L : List (V → Prop)) (a b : V) := ∃ B ∈ L, B a ∧ B b

theorem Together.flip {L : List (V → Prop)} {a b} (h : Together L a b) :
    Together L b a := by
  obtain ⟨B, hb, ha, hc⟩ := h
  exact ⟨B, hb, hc, ha⟩

namespace Marked

variable (M : Marked G)

theorem bags_cover {L : List (V → Prop)} (d : Decomposition G L) :
    ∀ a b, Close M.grow a b → Together (bags M L) a b := by
  have byEnd : ∀ a b, endBag a → endBag b → Together (bags M L) a b :=
    fun a b ha hb => ⟨endBag, by simp [bags], ha, hb⟩
  have byMark : ∀ a b, markedBag a → markedBag b → Together (bags M L) a b :=
    fun a b ha hb => ⟨markedBag, by simp [bags], ha, hb⟩
  have byJoint : ∀ a b, joint M a → joint M b → Together (bags M L) a b :=
    fun a b ha hb => ⟨joint M, by simp [bags], ha, hb⟩
  have raised : ∀ {A}, A ∈ L → raiseBag A ∈ bags M L := by
    intro A ha
    simp only [bags, List.mem_cons, List.mem_map]
    exact .inr (.inr (.inr ⟨A, ha, rfl⟩))
  have oldQ : ∀ v, Together (bags M L) (old v) q := by
    intro v
    obtain ⟨A, ha, hit, _⟩ := d.cover (a := v) (.inl rfl)
    exact ⟨raiseBag A, raised ha, .inr ⟨v, rfl, hit⟩, .inl rfl⟩
  have op : ∀ v, M.K v → Together (bags M L) (old v) p :=
    fun v h => byJoint _ _ (.inr (.inl (.inr ⟨v, rfl, h⟩))) (.inr (.inl (.inl rfl)))
  have or' : ∀ v, M.T v → Together (bags M L) (old v) r :=
    fun v h => byJoint _ _ (.inr (.inr (.inr ⟨v, rfl, h⟩))) (.inr (.inr (.inl rfl)))
  have bp : ∀ i, leftPair i → Together (bags M L) (pet i) p :=
    fun _ hi => byMark _ _ (.inl (left_k hi)) (.inl (.inl (.inl rfl)))
  have br : ∀ i, leftPair i → Together (bags M L) (pet i) r :=
    fun _ hi => byMark _ _ (.inl (left_k hi)) (.inl (.inr rfl))
  have eb : ∀ i, endBag (pet i : Tip V) := fun i => .inr ⟨i, rfl⟩
  have eq : endBag (q : Tip V) := .inl rfl
  have jp : joint M p := .inr (.inl (.inl rfl))
  have jq : joint M q := .inl rfl
  have jr : joint M r := .inr (.inr (.inl rfl))
  intro a b h
  cases a <;> cases b
  · rename_i u v
    have e : Close G u v := h.elim (fun x => .inl (old.inj x)) (fun x => .inr x)
    obtain ⟨A, ha, hu, hv⟩ := d.cover e
    exact ⟨raiseBag A, raised ha, .inr ⟨u, rfl, hu⟩, .inr ⟨v, rfl, hv⟩⟩
  · simp [Close, grow, relation] at h
  · exact op _ (h.resolve_left (by simp))
  · exact oldQ _
  · exact or' _ (h.resolve_left (by simp))
  · simp [Close, grow, relation] at h
  · exact byEnd _ _ (eb _) (eb _)
  · exact bp _ (h.resolve_left (by simp))
  · exact byEnd _ _ (eb _) eq
  · exact br _ (h.resolve_left (by simp))
  · exact (op _ (h.resolve_left (by simp))).flip
  · exact (bp _ (h.resolve_left (by simp))).flip
  · exact byJoint _ _ jp jp
  · exact byJoint _ _ jp jq
  · exact byJoint _ _ jp jr
  · exact (oldQ _).flip
  · exact byEnd _ _ eq (eb _)
  · exact byJoint _ _ jq jp
  · exact byJoint _ _ jq jq
  · exact byJoint _ _ jq jr
  · exact (or' _ (h.resolve_left (by simp))).flip
  · exact (br _ (h.resolve_left (by simp))).flip
  · exact byJoint _ _ jr jp
  · exact byJoint _ _ jr jq
  · exact byJoint _ _ jr jr

theorem grow_prepared (prep : Prepared M) : Prepared M.marks := by
  obtain ⟨L, d, small, P, parent, covers⟩ := prep
  exact ⟨bags M L, ⟨M.bags_tree d.tree parent covers, fun e => M.bags_cover d _ _ e⟩,
    M.bags_small small, markedBag, by simp [bags], fun _ h => h⟩

end Marked

/-- Keep the marked cliques and their common bag in the induction. -/
theorem construct (m : ℕ) :
    ∃ (V : Type) (fin : Fintype V) (G : Graph V) (M : Marked G),
      @Fintype.card V fin = 8 * m + 5 ∧ FiveHoled G ∧ NoCliqueCutset G ∧
      Nonempty (Packing G (m+1)) ∧ Deletes G (m+1) ∧ Prepared M := by
  induction m with
  | zero =>
    exact ⟨Fin 5, inferInstance, pentagon, baseMarks, by simp, pentagonFive,
      pentagonCuts, ⟨basePacking⟩, baseDeletes, base_prepared⟩
  | succ m ih =>
    obtain ⟨V, fin, G, M, size, five, cuts, ⟨P⟩, del, prep⟩ := ih
    refine ⟨Tip V, inferInstance, M.grow, M.marks, ?_, M.grow_five five, M.grow_cuts cuts,
      ⟨M.pack P⟩, M.grow_deletes del, M.grow_prepared prep⟩
    rw [card_tip, size]
    omega

/-- For every positive k there is a connected 5-holed graph on 8k − 3
vertices with no clique cutset, k pairwise anticomplete holes, exact
clique deletion number k and tree-independence number two. Moreover every
vertex set whose deletion makes it chordal contains k independent vertices. -/
theorem exact_family (k : ℕ) (positive : 0 < k) :
    ∃ (V : Type) (fin : Fintype V) (G : Graph V),
      @Fintype.card V fin = 8 * k - 3 ∧ Connected G ∧ FiveHoled G ∧ NoCliqueCutset G ∧
      Nonempty (Packing G k) ∧ Deletes G k ∧ (∀ j, Deletes G j → k ≤ j) ∧
      (∀ D, ChordalAfter G D → IndependentIn G D k) ∧ TreeIndependenceTwo G := by
  cases k with
  | zero => omega
  | succ m =>
    obtain ⟨V, fin, G, M, size, five, cuts, ⟨P⟩, del, prep⟩ := construct m
    obtain ⟨v, _⟩ := M.kExists
    have conn : Connected G := ⟨⟨v⟩, cuts _ (by intro a b ha; contradiction)⟩
    obtain ⟨L, tree, small, _⟩ := prep
    exact ⟨V, fin, G, by omega, conn, five, cuts, ⟨P⟩, del, fun _ => P.lower,
      fun _ => P.independent, ⟨L, tree, small⟩, (P.hole ⟨0, positive⟩).lower_tree⟩

end Barbados.Family

#print axioms Barbados.Family.exact_family
