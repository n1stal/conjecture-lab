module

/-
Adapted from Apache-2.0 code by the-omega-institute/trureturing, commit 1ed0b1ed34a812cf5e301ddb47dc02739ac3e6be, D5/S3/Combinatorics/Permutation/Verkama62*.lean.
Unchanged geometric ear construction and exact increment lemmas; removed original r=3 pressure argument and unrelated imports, combined modules, exposed cutoff/initial-count lemmas explicitly, adapted to Lean 4.36. Full license accompanies file. Not new research claims.
-/
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Zify
public import Mathlib.Tactic.IntervalCases

@[expose] public section


set_option maxHeartbeats 1600000
/- GID: D5/S3/Combinatorics/Permutation/Verkama62Local
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/Verkama62Local
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Terminal 3412 patterns obstruct northeast double ears after at most one cheap insertion. -/


/-! Local order arguments for northeast ears in permutation diagrams. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Permutation.Verkama62Local



/-- A terminal 3412: its second point is topmost and its fourth is rightmost. -/
structure Terminal {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) where
  a : Fin n
  b : Fin n
  c : Fin n
  d : Fin n
  ha : a ∈ S
  hb : b ∈ S
  hc : c ∈ S
  hd : d ∈ S
  hab : a < b
  hbc : b < c
  hcd : c < d
  hval₁ : π c < π d
  hval₂ : π d < π a
  hval₃ : π a < π b
  rightmost : ∀ i ∈ S, i ≤ d
  topmost : ∀ i ∈ S, π i ≤ π b

/-- In a fresh terminal pattern, the last three points and largest three values are fixed. -/
structure Fresh {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    extends Terminal π S where
  right : ∀ i ∈ S, i ≤ b ∨ i = c ∨ i = d
  top : ∀ i ∈ S, π i ≤ π d ∨ i = a ∨ i = b

/-- The order geometry of a northeast two-vertex ear, in the original coordinates. -/
structure Double {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) where
  u : Fin n
  v : Fin n
  x : Fin n
  y : Fin n
  hx : x ∈ S
  hy : y ∈ S
  hu : u ∉ S
  hv : v ∉ S
  hxy : x ≠ y
  hux : u < x
  hxv : x < v
  hvy : π v < π y
  hyu : π y < π u
  old_left : ∀ i ∈ S, i ≠ x → i < u
  old_below : ∀ i ∈ S, i ≠ y → π i < π v

/-- Every northeast double ear produces a fresh terminal 3412. -/
def Double.fresh {n : ℕ} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    (e : Double π S) : Fresh π (insert e.u (insert e.v S)) where
  a := e.y
  b := e.u
  c := e.x
  d := e.v
  ha := by simp [e.hy]
  hb := by simp
  hc := by simp [e.hx]
  hd := by simp
  hab := e.old_left e.y e.hy e.hxy.symm
  hbc := e.hux
  hcd := e.hxv
  hval₁ := e.old_below e.x e.hx e.hxy
  hval₂ := e.hvy
  hval₃ := e.hyu
  rightmost := by
    intro i hi
    simp only [Finset.mem_insert] at hi
    rcases hi with rfl | rfl | hi
    · exact (e.hux.trans e.hxv).le
    · exact le_rfl
    · by_cases h : i = e.x
      · exact h ▸ e.hxv.le
      · exact ((e.old_left i hi h).trans (e.hux.trans e.hxv)).le
  topmost := by
    intro i hi
    simp only [Finset.mem_insert] at hi
    rcases hi with rfl | rfl | hi
    · exact le_rfl
    · exact (e.hvy.trans e.hyu).le
    · by_cases h : i = e.y
      · exact h ▸ e.hyu.le
      · exact ((e.old_below i hi h).trans (e.hvy.trans e.hyu)).le
  right := by
    intro i hi
    simp only [Finset.mem_insert] at hi
    rcases hi with rfl | rfl | hi
    · exact Or.inl le_rfl
    · exact Or.inr (Or.inr rfl)
    · by_cases h : i = e.x
      · exact Or.inr (Or.inl h)
      · exact Or.inl (e.old_left i hi h).le
  top := by
    intro i hi
    simp only [Finset.mem_insert] at hi
    rcases hi with rfl | rfl | hi
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl le_rfl
    · by_cases h : i = e.y
      · exact Or.inr (Or.inl h)
      · exact Or.inl (e.old_below i hi h).le


end D5.S3.Combinatorics.Permutation.Verkama62Local

/- GID: D5/S3/Combinatorics/Permutation/Verkama62Persistence
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/Verkama62Persistence
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: A degree-two singleton preserves a terminal 3412 after a fresh northeast ear. -/


/-! The three extremal cases for a singleton of old-neighbour degree two. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Permutation.Verkama62Local



/-- Old points joined to an inserted point by an inversion. -/
def neighbours {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (x : Fin n) : Finset (Fin n) :=
  S.filter fun i => (i < x ∧ π x < π i) ∨ (x < i ∧ π i < π x)

theorem cutoff_two {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ)
    (a b c : α) (z : ℕ) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : f a < f b) (hbc : f b < f c)
    (htop : ∀ i ∈ S, f i ≤ f a ∨ i = b ∨ i = c)
    (hne : ∀ i ∈ S, f i ≠ z)
    (hcard : (S.filter fun i => z < f i).card = 2) : f a < z ∧ z < f b := by
  have hneab : a ≠ b := by intro h; subst h; omega
  have hneac : a ≠ c := by intro h; subst h; omega
  have hnebc : b ≠ c := by intro h; subst h; omega
  constructor
  · by_contra h
    have hz : z < f a := by have := hne a ha; omega
    have hsub : {a, b, c} ⊆ S.filter fun i => z < f i := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨ha, hz⟩
      · exact Finset.mem_filter.mpr ⟨hb, by omega⟩
      · exact Finset.mem_filter.mpr ⟨hc, by omega⟩
    have hcount := Finset.card_le_card hsub
    have hthree : ({a, b, c} : Finset α).card = 3 := by
      simp [hneab, hneac, hnebc]
    rw [hthree, hcard] at hcount
    omega
  · by_contra h
    have hz : f b < z := by have := hne b hb; omega
    have hsub : (S.filter fun i => z < f i) ⊆ {c} := by
      intro i hi
      obtain ⟨hi, hzi⟩ := Finset.mem_filter.mp hi
      rcases htop i hi with hia | rfl | rfl
      · omega
      · omega
      · simp
    have hcount := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hcount
    omega


end D5.S3.Combinatorics.Permutation.Verkama62Local

/- GID: D5/S3/Combinatorics/Permutation/Verkama62Count
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/Verkama62Count
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact inversion increments for singleton and northeast double additions. -/


/-! Each inversion is counted in its unique increasing position order. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Permutation.Verkama62Local

/-- The number of increasing-position inversion pairs within a set of positions. -/
def inversions {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : ℕ :=
  ∑ i ∈ S, ∑ j ∈ S, if i < j ∧ π j < π i then 1 else 0

/-- A singleton adds one inversion for each old neighbour, with no factor of two. -/
theorem inversions_insert {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (x : Fin n) (hx : x ∉ S) :
    inversions π (insert x S) = inversions π S + (neighbours π S x).card := by
  have hsplit : (neighbours π S x).card =
      (∑ i ∈ S, if i < x ∧ π x < π i then 1 else 0) +
      (∑ i ∈ S, if x < i ∧ π i < π x then 1 else 0) := by
    rw [neighbours, Finset.card_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h₁ : i < x ∧ π x < π i
    · have h₂ : ¬ (x < i ∧ π i < π x) := by omega
      simp [h₁, h₂]
    · by_cases h₂ : x < i ∧ π i < π x <;> simp [h₁, h₂]
  simp only [inversions, Finset.sum_insert hx, lt_self_iff_false, false_and, ite_false,
    zero_add, Finset.sum_add_distrib]
  rw [hsplit]
  omega

/-- A northeast double ear has one old neighbour at each new point and one edge
    between its two new points. -/
theorem Double.inversion_increment {n : ℕ} {π : Equiv.Perm (Fin n)}
    {S : Finset (Fin n)} (e : Double π S) :
    inversions π (insert e.u (insert e.v S)) = inversions π S + 3 := by
  have huv : e.u ≠ e.v := ne_of_lt (e.hux.trans e.hxv)
  have hvcount : neighbours π S e.v = {e.y} := by
    ext i
    simp only [neighbours, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, h | h⟩
      · by_contra hiy
        have := e.old_below i hi hiy
        omega
      · by_cases hix : i = e.x
        · have := e.hxv; subst i; omega
        · have := e.old_left i hi hix
          have := e.hux
          have := e.hxv
          omega
    · rintro rfl
      exact ⟨e.hy, Or.inl ⟨(e.old_left e.y e.hy e.hxy.symm).trans
        (e.hux.trans e.hxv), e.hvy⟩⟩
  have hucount : neighbours π (insert e.v S) e.u = {e.x, e.v} := by
    ext i
    simp only [neighbours, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | hi, h⟩
      · exact Or.inr rfl
      · left
        by_contra hix
        have hleft := e.old_left i hi hix
        have hbelow : π i < π e.u := by
          by_cases hiy : i = e.y
          · exact hiy ▸ e.hyu
          · exact (e.old_below i hi hiy).trans (e.hvy.trans e.hyu)
        rcases h with h | h <;> omega
    · rintro (rfl | rfl)
      · exact ⟨Or.inr e.hx, Or.inr ⟨e.hux,
          (e.old_below e.x e.hx e.hxy).trans (e.hvy.trans e.hyu)⟩⟩
      · exact ⟨Or.inl rfl, Or.inr ⟨e.hux.trans e.hxv, e.hvy.trans e.hyu⟩⟩
  rw [inversions_insert π (insert e.v S) e.u (by simp [huv, e.hu]),
    inversions_insert π S e.v e.hv, hvcount, hucount]
  have hxv : e.x ≠ e.v := ne_of_lt e.hxv
  simp [hxv]

end D5.S3.Combinatorics.Permutation.Verkama62Local

/- GID: D5/S3/Combinatorics/Permutation/Verkama62Charge
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/Verkama62Charge
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: An integer potential bounds every 351624-avoiding northeast ear run. -/


/-! The potential has three alternatives: unrestricted, terminal, and fresh. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Permutation.Verkama62Local



/-- Runs start at an induced triangle or 3412 and add singletons of old degree
    at least two or northeast double ears. -/
inductive EarRun {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) → Prop
  | triangle (a b c : Fin n) (hab : a < b) (hbc : b < c)
      (hba : π b < π a) (hcb : π c < π b) : EarRun π {a, b, c}
  | square (a b c d : Fin n) (hab : a < b) (hbc : b < c) (hcd : c < d)
      (hcdv : π c < π d) (hda : π d < π a) (habv : π a < π b) :
      EarRun π {a, b, c, d}
  | singleton {S : Finset (Fin n)} (run : EarRun π S) (x : Fin n) (hx : x ∉ S)
      (hdegree : 2 ≤ (neighbours π S x).card) : EarRun π (insert x S)
  | double {S : Finset (Fin n)} (run : EarRun π S) (e : Double π S) :
      EarRun π (insert e.u (insert e.v S))


theorem triangle_counts {n : ℕ} (π : Equiv.Perm (Fin n))
    (a b c : Fin n) (hab : a < b) (hbc : b < c)
    (hba : π b < π a) (hcb : π c < π b) :
    ({a, b, c} : Finset (Fin n)).card = 3 ∧ inversions π {a, b, c} = 3 := by
  have hac := hab.trans hbc
  have hca := hcb.trans hba
  have hneab := ne_of_lt hab
  have hneac := ne_of_lt hac
  have hnebc := ne_of_lt hbc
  simp [inversions, Finset.filter_insert, Finset.filter_singleton,
    hneab, hneac, hnebc, hab, hbc, hac, hba, hcb, hca,
    not_lt_of_ge hab.le, not_lt_of_ge hbc.le, not_lt_of_ge hac.le]

def square_fresh {n : ℕ} (π : Equiv.Perm (Fin n))
    (a b c d : Fin n) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hcdv : π c < π d) (hda : π d < π a) (habv : π a < π b) :
    Fresh π {a, b, c, d} where
  a := a
  b := b
  c := c
  d := d
  ha := by simp
  hb := by simp
  hc := by simp
  hd := by simp
  hab := hab
  hbc := hbc
  hcd := hcd
  hval₁ := hcdv
  hval₂ := hda
  hval₃ := habv
  rightmost := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> omega
  topmost := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> omega
  right := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> omega
  top := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> omega

theorem square_counts {n : ℕ} (π : Equiv.Perm (Fin n))
    (a b c d : Fin n) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hcdv : π c < π d) (hda : π d < π a) (habv : π a < π b) :
    ({a, b, c, d} : Finset (Fin n)).card = 4 ∧ inversions π {a, b, c, d} = 4 := by
  have hac := hab.trans hbc
  have had := hac.trans hcd
  have hbd := hbc.trans hcd
  have hca := hcdv.trans hda
  have hcb := hca.trans habv
  have hdb := hda.trans habv
  have hneab := ne_of_lt hab
  have hneac := ne_of_lt hac
  have hnead := ne_of_lt had
  have hnebc := ne_of_lt hbc
  have hnebd := ne_of_lt hbd
  have hnecd := ne_of_lt hcd
  simp [inversions, Finset.filter_insert, Finset.filter_singleton,
    hneab, hneac, hnead, hnebc, hnebd, hnecd,
    hab, hbc, hcd, hac, had, hbd, hcdv, hda, habv, hca, hcb, hdb,
    not_lt_of_ge hab.le, not_lt_of_ge hbc.le, not_lt_of_ge hcd.le,
    not_lt_of_ge hac.le, not_lt_of_ge had.le, not_lt_of_ge hbd.le,
    not_lt_of_ge habv.le, not_lt_of_ge hcdv.le]


end D5.S3.Combinatorics.Permutation.Verkama62Local

/- GID: D5/S3/Combinatorics/Permutation/Verkama62Graph
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/Verkama62Graph
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Ordinary deletion connectivity gives an anchored triangle or square in an inversion graph. -/


/-! The source graph is labelled by values, with the sign product evaluated in the integers. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Permutation.Verkama62Local

/-- The value-labelled inversion graph. A value and a position represented by
    `i : Fin n` denote the source label `i.val + 1`. -/
def valueGraph {n : ℕ} (π : Equiv.Perm (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := (((u.val : ℤ) + 1) - ((v.val : ℤ) + 1)) *
    ((((π.symm u).val : ℤ) + 1) - (((π.symm v).val : ℤ) + 1)) < 0
  symm := ⟨by
    intro u v h
    have heq : (((v.val : ℤ) + 1) - ((u.val : ℤ) + 1)) *
        ((((π.symm v).val : ℤ) + 1) - (((π.symm u).val : ℤ) + 1)) =
        (((u.val : ℤ) + 1) - ((v.val : ℤ) + 1)) *
        ((((π.symm u).val : ℤ) + 1) - (((π.symm v).val : ℤ) + 1)) := by ring
    rwa [heq]⟩
  loopless := ⟨by intro u; simp⟩

theorem value_adj {n : ℕ} (π : Equiv.Perm (Fin n)) (u v : Fin n) :
    (valueGraph π).Adj u v ↔
      (u < v ∧ π.symm v < π.symm u) ∨ (v < u ∧ π.symm u < π.symm v) := by
  change (((u.val : ℤ) + 1) - ((v.val : ℤ) + 1)) *
    ((((π.symm u).val : ℤ) + 1) - (((π.symm v).val : ℤ) + 1)) < 0 ↔ _
  rw [mul_neg_iff]
  constructor
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · right; constructor <;> omega
    · left; constructor <;> omega
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · right; constructor <;> omega
    · left; constructor <;> omega

private theorem two_neighbours {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 3 ≤ n)
    (hconn : G.Connected) (hdelete : ∀ v, (G.induce {v}ᶜ).Connected) (v : Fin n) :
    ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b := by
  classical
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨a, ha⟩ := hconn.preconnected.exists_adj_of_nontrivial v
  have hcard : ({v, a} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    have hpair := Finset.card_le_two (a := v) (b := a)
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  let v' : {w : Fin n // w ∈ ({a}ᶜ : Set (Fin n))} := ⟨v, by simpa using ha.ne⟩
  let b' : {w : Fin n // w ∈ ({a}ᶜ : Set (Fin n))} := ⟨b, by simpa using hb.2⟩
  letI : Nontrivial {w : Fin n // w ∈ ({a}ᶜ : Set (Fin n))} :=
    ⟨⟨v', b', by intro h; exact hb.1 (congrArg Subtype.val h).symm⟩⟩
  obtain ⟨c, hc⟩ := (hdelete a).preconnected.exists_adj_of_nontrivial v'
  have hca : c.val ≠ a := fun h => c.property (Set.mem_singleton_iff.mpr h)
  exact ⟨a, c.val, hca.symm, ha, hc⟩

/-- Every ordinarily vertex-2-connected inversion graph has an initial triangle
    or 3412 containing the original leftmost and bottommost points. -/
theorem anchored_start {n : ℕ} (π : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (hconn : (valueGraph π).Connected)
    (hdelete : ∀ v, ((valueGraph π).induce {v}ᶜ).Connected) :
    ∃ S : Finset (Fin n), EarRun π S ∧
      (⟨0, by omega⟩ : Fin n) ∈ S ∧ π.symm ⟨0, by omega⟩ ∈ S := by
  let z : Fin n := ⟨0, by omega⟩
  let o : Fin n := ⟨1, by omega⟩
  let i := π.symm z
  have hz (v : Fin n) : z ≤ v := by change 0 ≤ v.val; omega
  have hzπ : π i = z := π.apply_symm_apply z
  have hfirst : 2 ≤ (π z).val := by
    obtain ⟨a, b, hab, ha, hb⟩ := two_neighbours (valueGraph π) hn hconn hdelete (π z)
    rw [value_adj] at ha hb
    simp only [Equiv.symm_apply_apply] at ha hb
    have hal : a < π z := by rcases ha with ha | ha <;> have := hz (π.symm a) <;> omega
    have hbl : b < π z := by rcases hb with hb | hb <;> have := hz (π.symm b) <;> omega
    by_contra h
    have heq : a = b := Fin.ext (by omega)
    exact hab heq
  have hbottom : 2 ≤ i.val := by
    obtain ⟨a, b, hab, ha, hb⟩ := two_neighbours (valueGraph π) hn hconn hdelete z
    rw [value_adj] at ha hb
    have hal : π.symm a < i := by rcases ha with ha | ha <;> have := hz a <;> omega
    have hbl : π.symm b < i := by rcases hb with hb | hb <;> have := hz b <;> omega
    by_contra h
    have heq : π.symm a = π.symm b := Fin.ext (by omega)
    exact hab (π.symm.injective heq)
  by_cases hex : ∃ j : Fin n, z < j ∧ j < i ∧ z < π j ∧ π j < π z
  · obtain ⟨j, hzj, hji, hvj, hjv⟩ := hex
    exact ⟨{z, j, i}, EarRun.triangle z j i hzj hji hjv (hzπ ▸ hvj),
      by simp [z], by simp [i, z]⟩
  · have ho : z < o := by change 0 < 1; omega
    have hoi : o < i := by change 1 < i.val; omega
    have hzo : z < π o := by
      have hne : π o ≠ z := by
        intro h
        have heq : o = i := π.injective (h.trans hzπ.symm)
        exact (ne_of_lt hoi) heq
      have := hz (π o)
      exact lt_of_le_of_ne this hne.symm
    have htop : π z < π o := by
      have hne : π o ≠ π z := π.injective.ne (ne_of_gt ho)
      by_contra h
      exact hex ⟨o, ho, hoi, hzo, lt_of_le_of_ne (le_of_not_gt h) hne⟩
    let k := π.symm o
    have hk : π k = o := π.apply_symm_apply o
    have hzk : z < k := by
      have hne : k ≠ z := by
        intro h
        have := congrArg π h
        rw [hk] at this
        change (o : Fin n) = π z at this
        have : o.val = (π z).val := congrArg Fin.val this
        change 1 = (π z).val at this
        omega
      exact lt_of_le_of_ne (hz k) hne.symm
    have hik : i < k := by
      have hne : k ≠ i := by
        intro h
        have := congrArg π h
        rw [hk, hzπ] at this
        exact (ne_of_gt ho) this
      by_contra h
      have hki : k < i := lt_of_le_of_ne (le_of_not_gt h) hne
      have hov : o < π z := by change 1 < (π z).val; omega
      exact hex ⟨k, hzk, hki, hk ▸ ho, hk ▸ hov⟩
    have hov : o < π z := by change 1 < (π z).val; omega
    refine ⟨{z, o, i, k}, EarRun.square z o i k ho hoi hik ?_ ?_ htop,
      by simp [z], by simp [i, z]⟩
    · rw [hzπ, hk]; exact ho
    · rw [hk]; exact hov

end D5.S3.Combinatorics.Permutation.Verkama62Local

/- GID: D5/S3/Combinatorics/Permutation/Verkama62EarGeometry
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/Verkama62EarGeometry
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Anchored induced two-vertex ears have the precise northeast order geometry. -/


/-! Connectivity of the old stage after either attachment is deleted fixes the ear's orientation. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Permutation.Verkama62Local

private theorem reachable_invariant {V : Type*} {G : SimpleGraph V} (P : V → Prop)
    (hedge : ∀ a b, G.Adj a b → (P a ↔ P b)) {a b : V} (h : G.Reachable a b) :
    P a ↔ P b := by
  obtain ⟨walk⟩ := h
  induction walk with
  | nil => rfl
  | cons hadj tail ih => exact (hedge _ _ hadj).trans ih

private theorem uniform_side {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Set (Fin n))
    (u : Fin n) (hu : u ∉ S)
    (hconn : ((valueGraph π).induce (π '' S)).Connected)
    (hnon : ∀ i ∈ S, ¬ (valueGraph π).Adj (π u) (π i)) :
    (∀ i ∈ S, i < u ∧ π i < π u) ∨
      (∀ i ∈ S, u < i ∧ π u < π i) := by
  have hsplit (i : Fin n) (hi : i ∈ S) :
      (i < u ∧ π i < π u) ∨ (u < i ∧ π u < π i) := by
    have hne : i ≠ u := by intro h; exact hu (h ▸ hi)
    have hvne := π.injective.ne hne
    have hn := hnon i hi
    rw [value_adj] at hn
    simp only [Equiv.symm_apply_apply] at hn
    omega
  let H := (valueGraph π).induce (π '' S)
  have hposmem (v : {v // v ∈ π '' S}) : π.symm v.val ∈ S := by
    obtain ⟨i, hi, heq⟩ := v.property
    simpa [← heq] using hi
  have hedge (a b : {v // v ∈ π '' S}) (hadj : H.Adj a b) :
      π.symm a.val < u ↔ π.symm b.val < u := by
    have ha := hsplit _ (hposmem a)
    have hb := hsplit _ (hposmem b)
    simp only [Equiv.apply_symm_apply] at ha hb
    change (valueGraph π).Adj a.val b.val at hadj
    rw [value_adj] at hadj
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> omega
  obtain ⟨root⟩ := hconn.nonempty
  rcases hsplit _ (hposmem root) with hroot | hroot
  · left
    intro i hi
    let v : {v // v ∈ π '' S} := ⟨π i, i, hi, rfl⟩
    have hsame := reachable_invariant (fun a => π.symm a.val < u) hedge (hconn root v)
    have hbelow : i < u := by simpa [v] using hsame.mp hroot.1
    rcases hsplit i hi with h | h
    · exact h
    · omega
  · right
    intro i hi
    let v : {v // v ∈ π '' S} := ⟨π i, i, hi, rfl⟩
    have hsame := reachable_invariant (fun a => π.symm a.val < u) hedge (hconn root v)
    have habove : ¬ i < u := by
      intro h
      have : π.symm v.val < u := by simpa [v] using h
      have := hsame.mpr this
      omega
    rcases hsplit i hi with h | h
    · omega
    · exact h

/-- An induced three-edge ear with distinct old attachments. -/
structure PairEar {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) where
  u : Fin n
  v : Fin n
  x : Fin n
  y : Fin n
  hx : x ∈ S
  hy : y ∈ S
  hu : u ∉ S
  hv : v ∉ S
  hxy : x ≠ y
  huv : u < v
  hvu : π v < π u
  edge_u : (valueGraph π).Adj (π u) (π x)
  edge_v : (valueGraph π).Adj (π v) (π y)
  unique_u : ∀ i ∈ S, i ≠ x → ¬ (valueGraph π).Adj (π u) (π i)
  unique_v : ∀ i ∈ S, i ≠ y → ¬ (valueGraph π).Adj (π v) (π i)

/-- An induced two-vertex ear of an anchored stage has the exact northeast
    geometry. No avoidance or triangle-freeness assumption is used. -/
theorem PairEar.to_double {n : ℕ} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    (e : PairEar π S) (hsize : 3 ≤ S.card)
    (hdelete : ∀ w ∈ S, ((valueGraph π).induce (π '' ((S.erase w : Finset _) : Set _))).Connected)
    (z : Fin n) (hz : z.val = 0) (hanchor : z ∈ S) :
    ∃ d : Double π S, d.u = e.u ∧ d.v = e.v := by
  have hsides_u := uniform_side π ((S.erase e.x : Finset _) : Set _) e.u
    (by intro hi; exact e.hu (Finset.mem_of_mem_erase hi)) (hdelete e.x e.hx) (by
      intro i hi
      have hi' := Finset.mem_erase.mp hi
      exact e.unique_u i hi'.2 hi'.1)
  have hsides_v := uniform_side π ((S.erase e.y : Finset _) : Set _) e.v
    (by intro hi; exact e.hv (Finset.mem_of_mem_erase hi)) (hdelete e.y e.hy) (by
      intro i hi
      have hi' := Finset.mem_erase.mp hi
      exact e.unique_v i hi'.2 hi'.1)
  have hpair := Finset.card_le_two (a := e.x) (b := e.y)
  obtain ⟨w, hw, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {e.x, e.y}) (t := S) (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  have hwx : w ∈ S.erase e.x := Finset.mem_erase.mpr ⟨hnot.1, hw⟩
  have hwy : w ∈ S.erase e.y := Finset.mem_erase.mpr ⟨hnot.2, hw⟩
  have hyx : e.y ∈ S.erase e.x := Finset.mem_erase.mpr ⟨e.hxy.symm, e.hy⟩
  have hxy : e.x ∈ S.erase e.y := Finset.mem_erase.mpr ⟨e.hxy, e.hx⟩
  have heu := e.edge_u
  have hev := e.edge_v
  rw [value_adj] at heu hev
  simp only [Equiv.symm_apply_apply] at heu hev
  have huv := e.huv
  have hvu := e.hvu
  rcases hsides_u with hsu | hnu <;> rcases hsides_v with hsv | hnv
  · have hy := hsu e.y hyx
    have hx := hsv e.x hxy
    have hux : e.u < e.x := by rcases heu with heu | heu <;> omega
    have hvy : π e.v < π e.y := by rcases hev with hev | hev <;> omega
    refine ⟨{
      u := e.u, v := e.v, x := e.x, y := e.y,
      hx := e.hx, hy := e.hy, hu := e.hu, hv := e.hv, hxy := e.hxy,
      hux := hux, hxv := hx.1, hvy := hvy, hyu := hy.2,
      old_left := ?_, old_below := ?_ }, rfl, rfl⟩
    · intro i hi hne
      exact (hsu i (Finset.mem_erase.mpr ⟨hne, hi⟩)).1
    · intro i hi hne
      exact (hsv i (Finset.mem_erase.mpr ⟨hne, hi⟩)).2
  · have hwu := hsu w hwx
    have hwv := hnv w hwy
    omega
  · have hwu := hnu w hwx
    have hwv := hsv w hwy
    omega
  · have hx := hnv e.x hxy
    have hzleft : e.u < z := by
      by_cases hzx : z = e.x
      · rw [hzx]; exact huv.trans hx.1
      · exact (hnu z (Finset.mem_erase.mpr ⟨hzx, hanchor⟩)).1
    have : e.u.val < z.val := hzleft
    omega

private theorem boundary_pair {V : Type*} (G : SimpleGraph V) (S : Set V)
    (a b w : V) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (hw : w ∉ S)
    (hc : G.Connected) (hd : ∀ x, (G.induce {x}ᶜ).Connected) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∃ u ∉ S, ∃ v ∉ S, G.Adj u x ∧ G.Adj v y := by
  classical
  obtain ⟨p⟩ := hc a w
  obtain ⟨d, _, hx, hu⟩ := p.exists_boundary_dart S ha hw
  let r := if a = d.fst then b else a
  have hr : r ∈ S := by dsimp [r]; split <;> assumption
  have hrx : r ≠ d.fst := by
    dsimp [r]
    split_ifs with h
    · exact h ▸ hab.symm
    · exact h
  have hwx : w ≠ d.fst := by intro h; exact hw (h ▸ hx)
  let r' : {v // v ∈ ({d.fst}ᶜ : Set V)} := ⟨r, by simpa using hrx⟩
  let w' : {v // v ∈ ({d.fst}ᶜ : Set V)} := ⟨w, by simpa using hwx⟩
  obtain ⟨q⟩ := hd d.fst r' w'
  obtain ⟨e, _, hy, hv⟩ := q.exists_boundary_dart {v | v.val ∈ S} hr hw
  have hyx : e.fst.val ≠ d.fst := by
    intro h; exact e.fst.property (Set.mem_singleton_iff.mpr h)
  exact ⟨d.fst, hx, e.fst.val, hy, hyx.symm, d.snd, hu, e.snd.val, hv,
    d.adj.symm, e.adj.symm⟩

/-- Every proper anchored stage has either a singleton with two old neighbours
    or a northeast two-vertex ear. -/
theorem anchored_extension {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (hsize : 3 ≤ S.card)
    (hdelete : ∀ w ∈ S, ((valueGraph π).induce (π '' ((S.erase w : Finset _) : Set _))).Connected)
    (z b : Fin n) (hz : z.val = 0) (hb : (π b).val = 0)
    (hzb : z ≠ b) (hzS : z ∈ S) (hbS : b ∈ S)
    (hproper : S ≠ Finset.univ)
    (hc : (valueGraph π).Connected)
    (hd : ∀ v, ((valueGraph π).induce {v}ᶜ).Connected) :
    (∃ u ∉ S, 2 ≤ (neighbours π S u).card) ∨ Nonempty (Double π S) := by
  classical
  by_cases hsingle : ∃ u ∉ S, 2 ≤ (neighbours π S u).card
  · exact Or.inl hsingle
  right
  have hsmall (u : Fin n) (hu : u ∉ S) : (neighbours π S u).card ≤ 1 := by
    by_contra h
    exact hsingle ⟨u, hu, by omega⟩
  have hmem (u i : Fin n) : i ∈ neighbours π S u ↔
      i ∈ S ∧ (valueGraph π).Adj (π u) (π i) := by
    simp only [neighbours, Finset.mem_filter, value_adj, Equiv.symm_apply_apply]
    tauto
  obtain ⟨w, hw⟩ : ∃ w : Fin n, w ∉ S := by
    by_contra h
    push_neg at h
    exact hproper (Finset.eq_univ_of_forall h)
  have hw' : π w ∉ π '' (S : Set (Fin n)) := by
    rintro ⟨i, hi, heq⟩
    exact hw (π.injective heq ▸ hi)
  obtain ⟨X, hX, Y, hY, hXY, U, hU, V, hV, hUX, hVY⟩ :=
    boundary_pair (valueGraph π) (π '' (S : Set (Fin n))) (π z) (π b) (π w)
      ⟨z, hzS, rfl⟩ ⟨b, hbS, rfl⟩ (π.injective.ne hzb) hw' hc hd
  obtain ⟨x, hx, rfl⟩ := hX
  obtain ⟨y, hy, rfl⟩ := hY
  let u := π.symm U
  let v := π.symm V
  have hu : u ∉ S := by intro h; exact hU ⟨u, h, π.apply_symm_apply U⟩
  have hv : v ∉ S := by intro h; exact hV ⟨v, h, π.apply_symm_apply V⟩
  have hux : (valueGraph π).Adj (π u) (π x) := by simpa [u] using hUX
  have hvy : (valueGraph π).Adj (π v) (π y) := by simpa [v] using hVY
  have hxy : x ≠ y := fun h => hXY (congrArg π h)
  have unique (q a : Fin n) (hq : q ∉ S) (ha : a ∈ S)
      (he : (valueGraph π).Adj (π q) (π a)) :
      ∀ i ∈ S, i ≠ a → ¬ (valueGraph π).Adj (π q) (π i) := by
    intro i hi hia hei
    have hsub := Finset.card_le_one.mp (hsmall q hq)
    exact hia (hsub i ((hmem q i).mpr ⟨hi, hei⟩) a ((hmem q a).mpr ⟨ha, he⟩))
  have side (q a : Fin n) (hq : q ∉ S) (ha : a ∈ S)
      (he : (valueGraph π).Adj (π q) (π a)) :
      ∀ i ∈ S, i ≠ a → i < q ∧ π i < π q := by
    have hs := uniform_side π ((S.erase a : Finset _) : Set _) q
      (by intro hi; exact hq (Finset.mem_of_mem_erase hi)) (hdelete a ha) (by
        intro i hi
        exact unique q a hq ha he i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi))
    rcases hs with hs | hs
    · intro i hi hia
      exact hs i (Finset.mem_erase.mpr ⟨hia, hi⟩)
    · exfalso
      by_cases hza : z = a
      · have hba : b ≠ a := by intro h; exact hzb (hza.trans h.symm)
        have := (hs b (Finset.mem_erase.mpr ⟨hba, hbS⟩)).2
        change (π q).val < (π b).val at this
        omega
      · have := (hs z (Finset.mem_erase.mpr ⟨hza, hzS⟩)).1
        change q.val < z.val at this
        omega
  have hsy := side u x hu hx hux y hy hxy.symm
  have hsx := side v y hv hy hvy x hx hxy
  have eu := hux
  have ev := hvy
  rw [value_adj] at eu ev
  simp only [Equiv.symm_apply_apply] at eu ev
  have mk (q r a c : Fin n) (hq : q ∉ S) (hr : r ∉ S)
      (ha : a ∈ S) (hc' : c ∈ S) (hac : a ≠ c)
      (hqa : (valueGraph π).Adj (π q) (π a))
      (hrc : (valueGraph π).Adj (π r) (π c))
      (hqr : q < r) (hval : π r < π q) : Nonempty (Double π S) := by
    let e : PairEar π S := {
      u := q, v := r, x := a, y := c, hx := ha, hy := hc', hu := hq, hv := hr,
      hxy := hac, huv := hqr, hvu := hval, edge_u := hqa, edge_v := hrc,
      unique_u := unique q a hq ha hqa, unique_v := unique r c hr hc' hrc }
    obtain ⟨d, _, _⟩ := e.to_double hsize hdelete z hz hzS
    exact ⟨d⟩
  rcases eu with eu | eu <;> rcases ev with ev | ev
  · omega
  · exact mk v u y x hv hu hy hx hxy.symm hvy hux
      (ev.2.trans hsy.1) (eu.1.trans hsx.2)
  · exact mk u v x y hu hv hx hy hxy hux hvy
      (eu.2.trans hsx.1) (ev.1.trans hsy.2)
  · omega

end D5.S3.Combinatorics.Permutation.Verkama62Local

/- GID: D5/S3/Combinatorics/Permutation/Verkama62Run
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/Verkama62Run
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Northeast ear runs preserve connectedness after every single deletion. -/


/-! Connected induced stages are stable under the two permitted ear additions. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Permutation.Verkama62Local

private theorem conn_insert {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (x y : Fin n) (hy : y ∈ S)
    (hc : ((valueGraph π).induce (π '' (S : Set (Fin n)))).Connected)
    (he : (valueGraph π).Adj (π x) (π y)) :
    ((valueGraph π).induce (π '' ((insert x S : Finset _) : Set _))).Connected := by
  classical
  let T := π '' ((insert x S : Finset _) : Set _)
  have hsub : π '' (S : Set (Fin n)) ⊆ T := by
    rintro v ⟨i, hi, rfl⟩
    exact ⟨i, Finset.mem_insert_of_mem hi, rfl⟩
  let root : {v // v ∈ T} := ⟨π y, y, Finset.mem_insert_of_mem hy, rfl⟩
  have reach (v : {v // v ∈ T}) : ((valueGraph π).induce T).Reachable v root := by
    obtain ⟨i, hi, hval⟩ := v.property
    rcases Finset.mem_insert.mp hi with hix | hi
    · have he' : ((valueGraph π).induce T).Adj v root := by
        change (valueGraph π).Adj v.val (π y)
        rw [← hval, hix]
        exact he
      exact he'.reachable
    · have hm := (hc ⟨π i, i, hi, rfl⟩ ⟨π y, y, hy, rfl⟩).map
        ((valueGraph π).induceHomOfLE hsub).toHom
      have heq : ((valueGraph π).induceHomOfLE hsub).toHom ⟨π i, i, hi, rfl⟩ = v :=
        Subtype.ext hval
      rw [heq] at hm
      exact hm
  letI : Nonempty {v // v ∈ T} := ⟨root⟩
  refine ⟨?_⟩
  intro a b
  exact (reach a).trans (reach b).symm

private theorem small_connected {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (hne : S.Nonempty)
    (hsteps : ∀ i ∈ S, ∀ j ∈ S, i = j ∨ (valueGraph π).Adj (π i) (π j) ∨
      ∃ k ∈ S, (valueGraph π).Adj (π i) (π k) ∧ (valueGraph π).Adj (π k) (π j)) :
    ((valueGraph π).induce (π '' (S : Set (Fin n)))).Connected := by
  obtain ⟨r, hr⟩ := hne
  letI : Nonempty {v // v ∈ π '' (S : Set (Fin n))} := ⟨⟨π r, r, hr, rfl⟩⟩
  refine ⟨?_⟩
  rintro ⟨a, i, hi, rfl⟩ ⟨b, j, hj, rfl⟩
  rcases hsteps i hi j hj with rfl | he | ⟨k, hk, hik, hkj⟩
  · exact .refl _
  · exact SimpleGraph.Adj.reachable he
  · exact (SimpleGraph.Adj.reachable (G := (valueGraph π).induce (π '' (S : Set _)))
      (u := ⟨π i, i, hi, rfl⟩) (v := ⟨π k, k, hk, rfl⟩) hik).trans
        (SimpleGraph.Adj.reachable hkj)

private theorem erase_nonempty {n : ℕ} (S : Finset (Fin n)) (a b w : Fin n)
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) : (S.erase w).Nonempty := by
  classical
  by_cases h : a = w
  · exact ⟨b, Finset.mem_erase.mpr ⟨by intro h'; exact hab (h.trans h'.symm), hb⟩⟩
  · exact ⟨a, Finset.mem_erase.mpr ⟨h, ha⟩⟩

private theorem triangle_robust {n : ℕ} (π : Equiv.Perm (Fin n)) (a b c : Fin n)
    (hab : a < b) (hbc : b < c) (hba : π b < π a) (hcb : π c < π b) (w : Fin n) :
    ((valueGraph π).induce (π '' ((({a,b,c} : Finset _).erase w) : Set _))).Connected := by
  apply small_connected π _ (erase_nonempty _ a b w (by simp) (by simp) (ne_of_lt hab))
  intro i hi j hj
  have hi' := (Finset.mem_erase.mp hi).2
  have hj' := (Finset.mem_erase.mp hj).2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi' hj'
  have eab : (valueGraph π).Adj (π a) (π b) := by rw [value_adj]; simp; omega
  have ebc : (valueGraph π).Adj (π b) (π c) := by rw [value_adj]; simp; omega
  have eac : (valueGraph π).Adj (π a) (π c) := by rw [value_adj]; simp; omega
  rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;>
    first | exact .inl rfl | exact .inr (.inl eab) | exact .inr (.inl eab.symm)
          | exact .inr (.inl ebc) | exact .inr (.inl ebc.symm)
          | exact .inr (.inl eac) | exact .inr (.inl eac.symm)

private theorem square_robust {n : ℕ} (π : Equiv.Perm (Fin n)) (a b c d : Fin n)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hcv : π c < π d) (hda : π d < π a) (hav : π a < π b) (w : Fin n) :
    ((valueGraph π).induce (π '' ((({a,b,c,d} : Finset _).erase w) : Set _))).Connected := by
  classical
  apply small_connected π _ (erase_nonempty _ a b w (by simp) (by simp) (ne_of_lt hab))
  have eac : (valueGraph π).Adj (π a) (π c) := by rw [value_adj]; simp; omega
  have ead : (valueGraph π).Adj (π a) (π d) := by rw [value_adj]; simp; omega
  have ebc : (valueGraph π).Adj (π b) (π c) := by rw [value_adj]; simp; omega
  have ebd : (valueGraph π).Adj (π b) (π d) := by rw [value_adj]; simp; omega
  have common₁ : ∃ k ∈ ({a,b,c,d} : Finset _).erase w,
      (valueGraph π).Adj (π a) (π k) ∧ (valueGraph π).Adj (π k) (π b) := by
    by_cases h : c = w
    · exact ⟨d, Finset.mem_erase.mpr ⟨by intro h'; have := h.trans h'.symm; omega, by simp⟩,
        ead, ebd.symm⟩
    · exact ⟨c, Finset.mem_erase.mpr ⟨h, by simp⟩, eac, ebc.symm⟩
  have common₂ : ∃ k ∈ ({a,b,c,d} : Finset _).erase w,
      (valueGraph π).Adj (π c) (π k) ∧ (valueGraph π).Adj (π k) (π d) := by
    by_cases h : a = w
    · exact ⟨b, Finset.mem_erase.mpr ⟨by intro h'; have := h.trans h'.symm; omega, by simp⟩,
        ebc.symm, ebd⟩
    · exact ⟨a, Finset.mem_erase.mpr ⟨h, by simp⟩, eac.symm, ead⟩
  intro i hi j hj
  have hi' := (Finset.mem_erase.mp hi).2
  have hj' := (Finset.mem_erase.mp hj).2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi' hj'
  have common₁' : ∃ k ∈ ({a,b,c,d} : Finset _).erase w,
      (valueGraph π).Adj (π b) (π k) ∧ (valueGraph π).Adj (π k) (π a) := by
    obtain ⟨k,hk,h₁,h₂⟩ := common₁
    exact ⟨k,hk,h₂.symm,h₁.symm⟩
  have common₂' : ∃ k ∈ ({a,b,c,d} : Finset _).erase w,
      (valueGraph π).Adj (π d) (π k) ∧ (valueGraph π).Adj (π k) (π c) := by
    obtain ⟨k,hk,h₁,h₂⟩ := common₂
    exact ⟨k,hk,h₂.symm,h₁.symm⟩
  rcases hi' with rfl | rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl | rfl <;>
    first | exact .inl rfl | exact .inr (.inl eac) | exact .inr (.inl eac.symm)
          | exact .inr (.inl ead) | exact .inr (.inl ead.symm)
          | exact .inr (.inl ebc) | exact .inr (.inl ebc.symm)
          | exact .inr (.inl ebd) | exact .inr (.inl ebd.symm)
          | exact .inr (.inr common₁) | exact .inr (.inr common₁')
          | exact .inr (.inr common₂) | exact .inr (.inr common₂')

/-- Every permitted ear run remains connected after deleting any ambient point. -/
theorem EarRun.robust {n : ℕ} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    (run : EarRun π S) (w : Fin n) :
    ((valueGraph π).induce (π '' ((S.erase w : Finset _) : Set _))).Connected := by
  classical
  induction run with
  | triangle a b c hab hbc hba hcb => exact triangle_robust π a b c hab hbc hba hcb w
  | square a b c d hab hbc hcd hcv hda hav =>
    exact square_robust π a b c d hab hbc hcd hcv hda hav w
  | @singleton S run x hx hdegree ih =>
    by_cases hxw : x = w
    · subst w
      rw [Finset.erase_insert_eq_erase]
      exact ih
    · have hmany := hdegree
      obtain ⟨y, hy, hyw⟩ : ∃ y ∈ neighbours π S x, y ≠ w := by
        by_contra h
        have hsub : neighbours π S x ⊆ {w} := by
          intro y hy
          by_contra hne
          exact h ⟨y, hy, by simpa using hne⟩
        have := Finset.card_le_card hsub
        simp only [Finset.card_singleton] at this
        omega
      have hyS := (Finset.mem_filter.mp hy).1
      have he : (valueGraph π).Adj (π x) (π y) := by
        rw [value_adj]; simp only [Equiv.symm_apply_apply]
        rcases (Finset.mem_filter.mp hy).2 with h | h
        · exact .inl ⟨h.2,h.1⟩
        · exact .inr ⟨h.2,h.1⟩
      rw [Finset.erase_insert_of_ne hxw]
      exact conn_insert π (S.erase w) x y (Finset.mem_erase.mpr ⟨hyw, hyS⟩) ih he
  | @double S run e ih =>
    have eux : (valueGraph π).Adj (π e.u) (π e.x) := by
      rw [value_adj]; simp only [Equiv.symm_apply_apply]
      right; exact ⟨e.old_below e.x e.hx e.hxy |>.trans (e.hvy.trans e.hyu), e.hux⟩
    have evy : (valueGraph π).Adj (π e.v) (π e.y) := by
      rw [value_adj]; simp only [Equiv.symm_apply_apply]
      left; exact ⟨e.hvy, (e.old_left e.y e.hy e.hxy.symm).trans (e.hux.trans e.hxv)⟩
    have euv : (valueGraph π).Adj (π e.u) (π e.v) := by
      rw [value_adj]; simp only [Equiv.symm_apply_apply]
      right; exact ⟨e.hvy.trans e.hyu, e.hux.trans e.hxv⟩
    have huv : e.u ≠ e.v := ne_of_lt (e.hux.trans e.hxv)
    by_cases huw : e.u = w
    · have hyw : e.y ≠ w := by intro h; exact e.hu (huw.trans h.symm ▸ e.hy)
      have hvw : e.v ≠ w := fun h => huv (huw.trans h.symm)
      rw [huw, Finset.erase_insert_eq_erase, Finset.erase_insert_of_ne hvw]
      exact conn_insert π (S.erase w) e.v e.y (Finset.mem_erase.mpr ⟨hyw,e.hy⟩) ih evy
    · by_cases hvw : e.v = w
      · have hxw : e.x ≠ w := by intro h; exact e.hv (hvw.trans h.symm ▸ e.hx)
        rw [Finset.erase_insert_of_ne huw, hvw, Finset.erase_insert_eq_erase]
        exact conn_insert π (S.erase w) e.u e.x (Finset.mem_erase.mpr ⟨hxw,e.hx⟩) ih eux
      · by_cases hxw : e.x = w
        · have hyw : e.y ≠ w := by intro h; exact e.hxy (hxw.trans h.symm)
          have h₁ := conn_insert π (S.erase w) e.v e.y
            (Finset.mem_erase.mpr ⟨hyw,e.hy⟩) ih evy
          have h₂ := conn_insert π (insert e.v (S.erase w)) e.u e.v (by simp) h₁ euv
          rw [Finset.erase_insert_of_ne huw, Finset.erase_insert_of_ne hvw]
          exact h₂
        · have h₁ := conn_insert π (S.erase w) e.u e.x
            (Finset.mem_erase.mpr ⟨hxw,e.hx⟩) ih eux
          have h₂ := conn_insert π (insert e.u (S.erase w)) e.v e.u (by simp) h₁ euv.symm
          rw [Finset.erase_insert_of_ne huw, Finset.erase_insert_of_ne hvw, Finset.insert_comm]
          exact h₂

end D5.S3.Combinatorics.Permutation.Verkama62Local

/- GID: D5/S3/Combinatorics/Permutation/Verkama62Result
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/Verkama62Result
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The exact rational inversion bound for every ordinarily two-connected 351624-avoiding permutation. -/


/-! Ordinary vertex connectivity constructs a complete northeast ear run. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Permutation.Verkama62Local



private theorem run_size {n : ℕ} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    (run : EarRun π S) : 3 ≤ S.card := by
  classical
  induction run with
  | triangle a b c hab hbc hba hcb =>
    simp [ne_of_lt hab, ne_of_lt hbc, ne_of_lt (hab.trans hbc)]
  | square a b c d hab hbc hcd hcv hda hav =>
    simp [ne_of_lt hab, ne_of_lt hbc, ne_of_lt hcd, ne_of_lt (hab.trans hbc),
      ne_of_lt (hab.trans (hbc.trans hcd)), ne_of_lt (hbc.trans hcd)]
  | @singleton S run x hx hd ih =>
    have := Finset.card_le_card (Finset.subset_insert x S)
    omega
  | @double S run e ih =>
    have h₁ := Finset.card_le_card (Finset.subset_insert e.v S)
    have h₂ := Finset.card_le_card (Finset.subset_insert e.u (insert e.v S))
    omega

/-- The full ordinary connectivity hypothesis supplies an ear run on every point. -/
theorem complete_run {n : ℕ} (π : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (hc : (valueGraph π).Connected)
    (hd : ∀ v, ((valueGraph π).induce {v}ᶜ).Connected) : EarRun π Finset.univ := by
  classical
  let z : Fin n := ⟨0, by omega⟩
  let b := π.symm z
  have hz : z.val = 0 := rfl
  have hb : (π b).val = 0 := by simp [b, z]
  have hzb : z ≠ b := by
    intro h
    have hbz : π.symm z = z := h.symm
    letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨a, ha⟩ := hc.preconnected.exists_adj_of_nontrivial z
    rw [value_adj, hbz] at ha
    rcases ha with ha | ha
    · have := ha.2; change (π.symm a).val < 0 at this; omega
    · have := ha.1; change a.val < 0 at this; omega
  have finish : ∀ k : ℕ, ∀ S : Finset (Fin n), n - S.card = k →
      EarRun π S → z ∈ S → b ∈ S → EarRun π Finset.univ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S hk run hzS hbS
      by_cases hp : S = Finset.univ
      · simpa [hp] using run
      have hScard : S.card ≤ n := by
        simpa only [Finset.card_univ, Fintype.card_fin] using
          Finset.card_le_card (Finset.subset_univ S)
      rcases anchored_extension π S (run_size run) (fun w _ => run.robust w)
        z b hz hb hzb hzS hbS hp hc hd with ⟨u, hu, hdegree⟩ | he
      · let T := insert u S
        have hTcard : T.card = S.card + 1 := Finset.card_insert_of_notMem hu
        have hTle : T.card ≤ n := by
          simpa only [Finset.card_univ, Fintype.card_fin] using
            Finset.card_le_card (Finset.subset_univ T)
        exact ih (n - T.card) (by omega) T rfl (run.singleton u hu hdegree)
          (Finset.mem_insert_of_mem hzS) (Finset.mem_insert_of_mem hbS)
      · obtain ⟨e⟩ := he
        let T := insert e.u (insert e.v S)
        have huv : e.u ≠ e.v := ne_of_lt (e.hux.trans e.hxv)
        have hTcard : T.card = S.card + 2 := by
          dsimp [T]
          rw [Finset.card_insert_of_notMem (by simp [huv, e.hu]),
            Finset.card_insert_of_notMem e.hv]
        have hTle : T.card ≤ n := by
          simpa only [Finset.card_univ, Fintype.card_fin] using
            Finset.card_le_card (Finset.subset_univ T)
        exact ih (n - T.card) (by omega) T rfl (run.double e)
          (by simp [T, hzS]) (by simp [T, hbS])
  obtain ⟨S, run, hzS, hbS⟩ := anchored_start π hn hc hd
  exact finish _ S rfl run hzS hbS


end D5.S3.Combinatorics.Permutation.Verkama62Local


