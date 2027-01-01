module

public import Std

@[expose] public section

/-!
A finite counterexample to Cook, Dallard and Trotignon's Problem 8,
2024 Barbados Graph Theory Workshop, page 2.
https://people.maths.ox.ac.uk/nguyent/2024bbd.pdf#page=2

Vertices are numbered from zero. A set of vertices is an arbitrary
predicate, including when we quantify over the cliques being deleted.
The definitions of the question do not involve search bounds.
This file proves the negative answer via the specific finite graph.
The arbitrary-k construction and the tree decomposition are in the paper.
-/

namespace Barbados

variable {n : Nat}

/-- A finite undirected simple graph on the labelled vertex set Fin n. -/
structure Graph (n : Nat) where
  adj : Fin n → Fin n → Bool
  loopless : ∀ v, adj v v = false
  symmetric : ∀ v w, adj v w = adj w v

def Clique (G : Graph n) (S : Fin n → Prop) : Prop :=
  ∀ x y, S x → S y → x ≠ y → G.adj x y = true

/-- A walk using only vertices outside the deleted set. -/
inductive Walk (G : Graph n) (D : Fin n → Prop) : Fin n → Fin n → Prop where
  | start {x} : ¬ D x → Walk G D x x
  | step {x y z} : Walk G D x y → G.adj y z = true → ¬ D z → Walk G D x z

/-- No pair of surviving vertices is separated. A clique is a cutset
exactly when this predicate fails for that clique. -/
def ConnectedAfter (G : Graph n) (D : Fin n → Prop) : Prop :=
  ∀ x y, ¬ D x → ¬ D y → Walk G D x y

def Connected (G : Graph n) : Prop := 0 < n ∧ ConnectedAfter G (fun _ => False)

/-- Start at z, with the first edge z--u already taken. At each step u
must see its successor and no later vertex. A successor can see z only
if it ends the list. The last vertex must close the cycle back to z. -/
def Rim (G : Graph n) (z u : Fin n) : List (Fin n) → Prop
  | [] => G.adj u z = true
  | v :: vs =>
    G.adj u v = true ∧ (∀ w ∈ vs, G.adj u w = false) ∧
    (vs ≠ [] → G.adj v z = false) ∧ Rim G z v vs

/-- A cyclic listing of distinct vertices, with no chords. -/
def Hole (G : Graph n) (xs : List (Fin n)) : Prop :=
  4 ≤ xs.length ∧ xs.Nodup ∧
  match xs with
  | z :: u :: tail => G.adj z u = true ∧ Rim G z u tail
  | _ => False

def FiveHoled (G : Graph n) : Prop := ∀ xs, Hole G xs → xs.length = 5

/-- Deletion is induced, so the remaining graph is chordal precisely
when each hole of the original graph meets the deleted set. -/
def ChordalAfter (G : Graph n) (D : Fin n → Prop) : Prop :=
  ∀ xs, Hole G xs → ∃ x ∈ xs, D x

def CoconutSeparable (G : Graph n) : Prop :=
  (∃ C, Clique G C ∧ ¬ ConnectedAfter G C) ∨
  (∃ K L, Clique G K ∧ Clique G L ∧ ChordalAfter G (fun v => K v ∨ L v))

def Problem8 : Prop :=
  ∀ (m : Nat) (G : Graph m), Connected G → FiveHoled G → CoconutSeparable G

/-- Grow an induced path. The candidates omit the start and all used
vertices, and exclude the neighbours of every internal vertex already
passed. Running out of fuel gives false. -/
def extendOK (G : Graph n) (z : Fin n) :
    Nat → Fin n → List (Fin n) → Nat → Bool
  | 0, _, _, _ => false
  | f+1, u, pool, len => pool.all fun v =>
      if G.adj u v then
        if G.adj v z then len + 1 == 3 || len + 1 == 5
        else extendOK G z f v (pool.filter fun w => w != v && !G.adj u w) (len + 1)
      else true

def checkHoles (G : Graph n) (fuel : Nat) : Bool :=
  let all := List.finRange n
  all.all fun z => all.all fun u =>
    if G.adj z u then
      extendOK G z fuel u (all.filter fun w => w != z && w != u) 2
    else true

/-- Soundness is independent of the fuel choice. The suffix of an
actual hole keeps every unused cycle vertex in the candidate pool.
If the next vertex closes back at z, no further suffix is possible. -/
theorem extendOK_sound (G : Graph n) (z : Fin n) (fuel : Nat)
    (u : Fin n) (pool : List (Fin n)) (len : Nat) (tail : List (Fin n))
    (ok : extendOK G z fuel u pool len = true)
    (room : ∀ w ∈ tail, w ∈ pool) (nd : tail.Nodup)
    (rest : Rim G z u tail) (ne : tail ≠ [])
    (long : 4 ≤ len + tail.length) : len + tail.length = 5 := by
  induction fuel generalizing u pool len tail with
  | zero => simp [extendOK] at ok
  | succ f ih =>
    cases tail with
    | nil => exact False.elim (ne rfl)
    | cons v vs =>
      rw [Rim] at rest
      obtain ⟨step, avoid, noClose, next⟩ := rest
      rw [extendOK] at ok
      have hv := List.all_eq_true.mp ok v (room v (by simp))
      rw [ite_eq_left step] at hv
      cases vs with
      | nil =>
        rw [Rim] at next
        rw [ite_eq_left next, Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hv
        simp only [List.length_cons, List.length_nil] at long ⊢
        omega
      | cons w ws =>
        have nz : w :: ws ≠ [] := by simp
        have no := noClose nz
        rw [ite_eq_right (Bool.eq_false_iff.mp no)] at hv
        obtain ⟨notmem, distinct⟩ := List.nodup_cons.mp nd
        have room' : ∀ a ∈ w :: ws, a ∈ pool.filter (fun t => t != v && !G.adj u t) := by
          intro a ha
          have av : a ≠ v := fun e => notmem (e ▸ ha)
          exact List.mem_filter.mpr ⟨room a (List.mem_cons_of_mem _ ha), by
            simp [av, avoid a ha]⟩
        have eq : len + (v :: w :: ws).length = len + 1 + (w :: ws).length := by
          simp only [List.length_cons]
          omega
        rw [eq] at long ⊢
        exact ih v _ _ _ hv room' distinct next nz long

theorem checkHoles_sound (G : Graph n) (fuel : Nat)
    (ok : checkHoles G fuel = true) : FiveHoled G := by
  intro xs h
  obtain ⟨long, nd, edges⟩ := h
  match xs with
  | [] => contradiction
  | [_] => contradiction
  | z :: u :: tail =>
    change G.adj z u = true ∧ Rim G z u tail at edges
    obtain ⟨first, rest⟩ := edges
    unfold checkHoles at ok
    have hu := List.all_eq_true.mp (List.all_eq_true.mp ok z (List.mem_finRange z))
      u (List.mem_finRange u)
    rw [ite_eq_left first] at hu
    obtain ⟨hz, nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨hu', unique⟩ := List.nodup_cons.mp nd'
    have room : ∀ w ∈ tail, w ∈ (List.finRange n).filter (fun t => t != z && t != u) := by
      intro w hw
      have wz : w ≠ z := fun e => hz (List.mem_cons_of_mem _ (e ▸ hw))
      have wu : w ≠ u := fun e => hu' (e ▸ hw)
      exact List.mem_filter.mpr ⟨List.mem_finRange w, by simp [wz, wu]⟩
    have ne : tail ≠ [] := by intro e; simp [e] at long
    simp only [List.length_cons] at long ⊢
    have proof := extendOK_sound G z fuel u _ _ tail hu room unique rest ne (by omega)
    omega

/-- Process the surviving vertices, adding one whenever a previously
reached vertex witnesses an edge to it. Repetition in seen is harmless. -/
def scan (G : Graph n) : List (Fin n) → List (Fin n) → List (Fin n)
  | [], seen => seen
  | v :: vs, seen =>
    if seen.any (fun w => G.adj w v) then scan G vs (v :: seen)
    else scan G vs seen

def spans (G : Graph n) (cut : List (Fin n)) : Bool :=
  let live := (List.finRange n).filter (fun x => !cut.contains x)
  match live with
  | [] => true
  | root :: _ =>
    let found := scan G live (scan G live (scan G live [root]))
    live.all (fun v => found.contains v)

/-- Split on membership in the prospective clique. The inclusion branch
is necessary only when v is compatible with every vertex already chosen. -/
def checkCuts (G : Graph n) : List (Fin n) → List (Fin n) → Bool
  | [], cut => spans G cut
  | v :: vs, cut =>
    checkCuts G vs cut &&
      (if cut.all (fun w => v == w || G.adj v w)
       then checkCuts G vs (v :: cut)
       else true)

theorem Walk.prepend {G : Graph n} {D : Fin n → Prop} {a b c : Fin n}
    (walk : Walk G D a b) (e : G.adj c a = true) (hc : ¬ D c) :
    Walk G D c b := by
  induction walk with
  | start ha => exact .step (.start hc) e ha
  | step _ f hb ih => exact .step ih f hb

theorem Walk.fromRoot {G : Graph n} {D : Fin n → Prop} {r a b : Fin n}
    (ra : Walk G D r a) (rb : Walk G D r b) : Walk G D a b := by
  induction ra with
  | start _ => exact rb
  | step _ e ha ih => exact ih.prepend ((G.symmetric _ _).trans e) ha

theorem scan_sound (G : Graph n) (D : Fin n → Prop) (r : Fin n)
    (xs seen : List (Fin n)) (live : ∀ x ∈ xs, ¬ D x)
    (reach : ∀ x ∈ seen, Walk G D r x) :
    ∀ x ∈ scan G xs seen, Walk G D r x := by
  induction xs generalizing seen with
  | nil => exact reach
  | cons v vs ih =>
    have tail : ∀ x ∈ vs, ¬ D x := fun x hx => live x (List.mem_cons_of_mem _ hx)
    rw [scan]
    split
    next test =>
      obtain ⟨w, hw, edge⟩ := List.any_eq_true.mp test
      apply ih _ tail
      intro x hx
      rcases List.mem_cons.mp hx with eq | mem
      · subst x
        exact .step (reach w hw) edge (live v (by simp))
      · exact reach x mem
    next => exact ih _ tail reach

theorem spans_sound (G : Graph n) (D : Fin n → Prop) (cut : List (Fin n))
    (exactCut : ∀ v, v ∈ cut ↔ D v) (ok : spans G cut = true) :
    ConnectedAfter G D := by
  intro x y hx hy
  have membership : ∀ v, v ∈ (List.finRange n).filter (fun x => !cut.contains x) ↔ ¬ D v := by
    intro v
    rw [List.mem_filter]
    simp [List.mem_finRange, Bool.eq_false_iff, exactCut]
  unfold spans at ok
  dsimp only at ok
  generalize (List.finRange n).filter (fun x => !cut.contains x) = live at membership ok
  have xmem := (membership x).mpr hx
  have ymem := (membership y).mpr hy
  cases live with
  | nil => contradiction
  | cons r rs =>
    have alive : ∀ v ∈ r :: rs, ¬ D v := fun v => (membership v).mp
    have seed : ∀ v ∈ [r], Walk G D r v := by
      intro v hv
      have eq : v = r := by simpa using hv
      subst v
      exact .start (alive r (by simp))
    have step := scan_sound G D r (r :: rs)
    have reached := step _ alive (step _ alive (step _ alive seed))
    have h : ∀ v ∈ r :: rs, Walk G D r v := by
      intro v hv
      exact reached v (List.contains_iff_mem.mp (List.all_eq_true.mp ok v hv))
    exact (h x xmem).fromRoot (h y ymem)

/-- The selected vertices lie in C, and the rest of C is still available.
Follow membership in C down the decision tree to its connectivity test. -/
theorem checkCuts_sound (G : Graph n) (C : Fin n → Prop) (clique : Clique G C)
    (todo cut : List (Fin n)) (ok : checkCuts G todo cut = true)
    (inside : ∀ x ∈ cut, C x) (cover : ∀ x, C x → x ∈ cut ∨ x ∈ todo) :
    ConnectedAfter G C := by
  induction todo generalizing cut with
  | nil =>
    apply spans_sound G C cut _ ok
    exact fun x => ⟨inside x, fun hx => (cover x hx).resolve_right (List.not_mem_nil)⟩
  | cons v vs ih =>
    rw [checkCuts, Bool.and_eq_true] at ok
    by_cases keep : C v
    · have compat : cut.all (fun w => v == w || G.adj v w) = true := by
        apply List.all_eq_true.mpr
        intro w mem
        rw [Bool.or_eq_true, beq_iff_eq]
        by_cases eq : v = w
        · exact .inl eq
        · exact .inr (clique v w keep (inside w mem) eq)
      rw [ite_eq_left compat] at ok
      apply ih (v :: cut) ok.2
      · intro w hw
        rcases List.mem_cons.mp hw with e | old
        · exact e.symm ▸ keep
        · exact inside w old
      · intro w hw
        rcases cover w hw with old | rest
        · exact .inl (List.mem_cons_of_mem _ old)
        · rcases List.mem_cons.mp rest with eq | later
          · exact .inl (List.mem_cons.mpr (.inl eq))
          · exact .inr later
    · apply ih cut ok.1 inside
      intro w hw
      rcases cover w hw with old | rest
      · exact .inl old
      · exact .inr ((List.mem_cons.mp rest).resolve_left (fun e => keep (e ▸ hw)))

/-- Adjacency masks of the 21-vertex example in section 5.
The order is a0..a4, b0..b4, p2, q2, r2, d0..d4, p3, q3, r3.
Bit j of row i records the edge from i to j. -/
def rows : List Nat :=
  [527378, 527365, 526346, 530452, 526345,
   792128, 791712, 526656, 1575552, 526624,
   790627, 1573791, 787560,
   1458176, 1351680, 606208, 688128, 598016,
   1078368, 237567, 289024]

def edge (x y : Fin 21) : Bool := (rows.getD x.val 0).testBit y.val

def exampleGraph : Graph 21 where
  adj := edge
  loopless := by
    have h : (List.finRange 21).all (fun i => !edge i i) = true := by decide +kernel
    intro i
    simpa using List.all_eq_true.mp h i (List.mem_finRange i)
  symmetric := by
    have h : (List.finRange 21).all (fun i =>
        (List.finRange 21).all (fun j => edge i j == edge j i)) = true := by decide +kernel
    intro i j
    exact beq_iff_eq.mp (List.all_eq_true.mp
      (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j))

/-- No vertex is shared and no edge runs between the two lists. -/
def Anticomplete (G : Graph n) (A B : List (Fin n)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, x ≠ y ∧ G.adj x y = false

theorem Anticomplete.excludes {G : Graph n} {A B : List (Fin n)}
    (sep : Anticomplete G A B) {K : Fin n → Prop} (cl : Clique G K)
    {x y : Fin n} (hx : x ∈ A) (hy : y ∈ B) (kx : K x) (ky : K y) : False := by
  obtain ⟨ne, no⟩ := sep x hx y hy
  exact Bool.eq_false_iff.mp no (cl x y kx ky ne)

/-- Any clique hits at most one of three pairwise anticomplete holes.
The two cliques may coincide, intersect, or be empty. -/
theorem threeHoles {G : Graph n} {A B C : List (Fin n)}
    (ha : Hole G A) (hb : Hole G B) (hc : Hole G C)
    (ab : Anticomplete G A B) (ac : Anticomplete G A C) (bc : Anticomplete G B C)
    (K L : Fin n → Prop) (hk : Clique G K) (hl : Clique G L) :
    ¬ ChordalAfter G (fun v => K v ∨ L v) := by
  intro hit
  obtain ⟨x, hx, dx⟩ := hit A ha
  obtain ⟨y, hy, dy⟩ := hit B hb
  obtain ⟨z, hz, dz⟩ := hit C hc
  rcases dx with kx | lx
  · rcases dy with ky | ly
    · exact ab.excludes hk hx hy kx ky
    · rcases dz with kz | lz
      · exact ac.excludes hk hx hz kx kz
      · exact bc.excludes hl hy hz ly lz
  · rcases dy with ky | ly
    · rcases dz with kz | lz
      · exact bc.excludes hk hy hz ky kz
      · exact ac.excludes hl hx hz lx lz
    · exact ab.excludes hl hx hy lx ly

def A : List (Fin 21) := [0, 1, 2, 3, 4]
def B : List (Fin 21) := [5, 6, 7, 8, 9]
def D : List (Fin 21) := [13, 14, 15, 16, 17]

theorem holeA : Hole exampleGraph A := by
  simp [A, Hole, Rim]
  decide +kernel

theorem holeB : Hole exampleGraph B := by
  simp [B, Hole, Rim]
  decide +kernel

theorem holeD : Hole exampleGraph D := by
  simp [D, Hole, Rim]
  decide +kernel

theorem noTwoCliques (K L : Fin 21 → Prop) (hk : Clique exampleGraph K)
    (hl : Clique exampleGraph L) :
    ¬ ChordalAfter exampleGraph (fun v => K v ∨ L v) := by
  apply threeHoles holeA holeB holeD _ _ _ K L hk hl
  all_goals
    simp [Anticomplete, A, B, D]
    decide +kernel

/- Both closed computations run in the Lean kernel. A shortfall of
fuel or too few passes over the vertices cannot produce a positive test. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem holeCheck : checkHoles exampleGraph 14 = true := by decide +kernel

/- The enumerator prunes only extensions incompatible with a clique.
The separate soundness argument above covers arbitrary predicates C. -/
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cutCheck : checkCuts exampleGraph (List.finRange 21) [] = true := by decide +kernel

theorem noCliqueCutset (C : Fin 21 → Prop) (cl : Clique exampleGraph C) :
    ConnectedAfter exampleGraph C :=
  checkCuts_sound exampleGraph C cl (List.finRange 21) [] cutCheck
    (by simp) (fun v _ => .inr (List.mem_finRange v))

theorem graphConnected : Connected exampleGraph :=
  ⟨by decide, noCliqueCutset _ (by simp [Clique])⟩

theorem graphFiveHoled : FiveHoled exampleGraph :=
  checkHoles_sound exampleGraph 14 holeCheck

theorem graphNotCoconut : ¬ CoconutSeparable exampleGraph := by
  rintro (⟨C, cl, cut⟩ | ⟨K, L, hk, hl, hit⟩)
  · exact cut (noCliqueCutset C cl)
  · exact noTwoCliques K L hk hl hit

theorem counterexample :
    ∃ G : Graph 21, Connected G ∧ FiveHoled G ∧ ¬ CoconutSeparable G :=
  ⟨exampleGraph, graphConnected, graphFiveHoled, graphNotCoconut⟩

/-- Negative answer to Barbados 2024, Problem 8. -/
theorem problem8_false : ¬ Problem8 :=
  fun claimed => graphNotCoconut (claimed 21 exampleGraph graphConnected graphFiveHoled)

end Barbados

#print axioms Barbados.counterexample
#print axioms Barbados.problem8_false
