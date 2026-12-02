module
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Digits.Lemmas
@[expose] public section

namespace UniquePathLabel

open scoped BigOperators

/-- List of labels encountered by a walk, in its direction of traversal. -/
def walkLabels {V : Type*} {G : SimpleGraph V} {A : Type*} (ell : V → V → A) :
    {u v : V} → G.Walk u v → List A
  | _, _, .nil => []
  | u, _, .cons (v := w) _ p => ell u w :: walkLabels ell p

/-- Source definition: real labels on undirected edges; at most one nondecreasing
simple path between any ordered pair of vertices. -/
def GoodLabel {V : Type*} (G : SimpleGraph V) (ell : V → V → ℝ) : Prop :=
  (∀ u v, G.Adj u v → ell u v = ell v u) ∧
  ∀ u v (p q : G.Walk u v), p.IsPath → q.IsPath →
    (walkLabels ell p).Pairwise (· ≤ ·) →
    (walkLabels ell q).Pairwise (· ≤ ·) → p = q

/-- The sum of numbers of 1's in the binary expansions of 0,...,n-1. -/
def binaryWeight (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (Nat.digits 2 i).count 1

/-- The conjectured upper bound from the concluding remarks of
Mehrabian--Mitsche--Prałat, arXiv:1211.2641v1. -/
def PopcountUpper : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (ell : V → V → ℝ),
    GoodLabel G ell → Nat.card G.edgeSet ≤ binaryWeight (Fintype.card V)

end UniquePathLabel


namespace UniquePathLabel

abbrev V18 := Fin 9 × Bool
abbrev Round := Fin 4

def shift (r : Round) : Fin 9 :=
  if r = 0 then 0 else if r = 1 then 1 else if r = 2 then 3 else 7

def step (u : V18) (r : Round) : V18 :=
  if u.2 then (u.1 - shift r, false) else (u.1 + shift r, true)

theorem step_involutive : ∀ (u : V18) (r : Round), step (step u r) r = u := by
  decide +kernel

theorem step_ne : ∀ (u : V18) (r : Round), step u r ≠ u := by
  decide +kernel

theorem step_round_inj : ∀ (u : V18) (r s : Round), step u r = step u s → r = s := by
  decide +kernel

def G18 : SimpleGraph V18 where
  Adj u v := ∃ r : Round, step u r = v
  symm := ⟨by
    intro u v h
    obtain ⟨r, rfl⟩ := h
    exact ⟨r, step_involutive u r⟩⟩
  loopless := ⟨by
    intro u h
    obtain ⟨r, hr⟩ := h
    exact step_ne u r hr⟩

instance : DecidableRel G18.Adj := fun u v => inferInstanceAs (Decidable (∃ r : Round, step u r = v))

def roundLabel (u v : V18) : Round :=
  if step u 0 = v then 0
  else if step u 1 = v then 1
  else if step u 2 = v then 2 else 3

theorem step_roundLabel : ∀ u v, G18.Adj u v → step u (roundLabel u v) = v := by
  decide +kernel

theorem roundLabel_symm : ∀ u v, G18.Adj u v → roundLabel u v = roundLabel v u := by
  decide +kernel

/-- Traverse the distinct perfect matchings in the listed order. -/
def traverse (u : V18) : List Round → V18
  | [] => u
  | r :: rs => traverse (step u r) rs

def possibleLists : List (List Round) := ([0,1,2,3] : List Round).sublists'

theorem possibleLists_complete {rs : List Round} (h : rs.Pairwise (· < ·)) :
    rs ∈ possibleLists := by
  have hs : ∀ r : Round, r ∈ ([0,1,2,3] : List Round) := by decide +kernel
  have hn : rs.Nodup := h.imp (fun hlt => ne_of_lt hlt)
  have hp := List.subperm_of_subset hn (fun r _ => hs r)
  apply List.mem_sublists'.2
  exact List.sublist_of_subperm_of_pairwise (r := (· ≤ ·)) hp
    (h.imp (fun hlt => le_of_lt hlt)) (by decide +kernel)

def endpointsCheck (u : V18) : Bool :=
  possibleLists.all (fun rs => possibleLists.all (fun ts =>
    decide (traverse u rs = traverse u ts → rs = ts)))

theorem endpointsCheck_pass : ∀ u : V18, endpointsCheck u = true := by
  decide +kernel

theorem traverse_inj {u : V18} {rs ts : List Round} (hr : rs.Pairwise (· < ·))
    (ht : ts.Pairwise (· < ·)) (h : traverse u rs = traverse u ts) : rs = ts := by
  have h1 := List.all_eq_true.mp (endpointsCheck_pass u) rs (possibleLists_complete hr)
  have h2 := List.all_eq_true.mp h1 ts (possibleLists_complete ht)
  exact of_decide_eq_true h2 h

end UniquePathLabel


namespace UniquePathLabel

open SimpleGraph

theorem traverse_walk {u v : V18} (p : G18.Walk u v) :
    traverse u (walkLabels roundLabel p) = v := by
  induction p with
  | nil => rfl
  | @cons u w v h p ih =>
      change traverse (step u (roundLabel u w)) (walkLabels roundLabel p) = v
      rw [step_roundLabel u w h]
      exact ih

theorem consecutive_ne {u w v : V18} (h : G18.Adj u w)
    (h' : G18.Adj w v) (hn : u ≠ v) : roundLabel u w ≠ roundLabel w v := by
  intro he
  have h1 := step_roundLabel u w h
  have h2 := step_roundLabel w v h'
  have h3 := step_involutive u (roundLabel u w)
  rw [h1, he, h2] at h3
  exact hn h3.symm

theorem strict_walk_labels {u v : V18} (p : G18.Walk u v) (hp : p.IsPath)
    (hmono : (walkLabels roundLabel p).Pairwise (· ≤ ·)) :
    (walkLabels roundLabel p).Pairwise (· < ·) := by
  induction p with
  | nil => simp [walkLabels]
  | @cons u w v h p ih =>
      have hcons : (roundLabel u w :: walkLabels roundLabel p).Pairwise (· ≤ ·) := hmono
      have ht := ih hp.of_cons (List.pairwise_cons.mp hcons).2
      change (roundLabel u w :: walkLabels roundLabel p).Pairwise (· < ·)
      refine List.pairwise_cons.mpr ⟨?_, ht⟩
      intro a ha
      cases p with
      | nil => simp [walkLabels] at ha
      | @cons w' z v' h' p' =>
          have hneq : u ≠ z := by
            intro he
            have hn := (Walk.cons_isPath_iff _ _).1 hp
            apply hn.2
            simp [he]
          have hlt : roundLabel u w < roundLabel w z := by
            exact lt_of_le_of_ne ((List.pairwise_cons.mp hcons).1 _
              (by simp [walkLabels])) (consecutive_ne h h' hneq)
          change a ∈ roundLabel w z :: walkLabels roundLabel p' at ha
          rcases List.mem_cons.mp ha with he | hrest
          · simpa [he] using hlt
          · exact lt_trans hlt ((List.pairwise_cons.mp ht).1 _ hrest)

theorem walkLabels_inj {u v : V18} (p q : G18.Walk u v)
    (he : walkLabels roundLabel p = walkLabels roundLabel q) : p = q := by
  induction p with
  | nil =>
      cases q with
      | nil => rfl
      | cons h q => simp [walkLabels] at he
  | @cons u w v h p ih =>
      cases q with
      | nil => simp [walkLabels] at he
      | @cons u' w' v' h' q =>
          have hs : roundLabel u w = roundLabel u w' ∧
              walkLabels roundLabel p = walkLabels roundLabel q := by
            exact List.cons.inj he
          have hw : w = w' := by
            rw [← step_roundLabel u w h, ← step_roundLabel u w' h', hs.1]
          subst w'
          have hq := ih q hs.2
          subst q
          rfl

def realLabel (u v : V18) : ℝ := (roundLabel u v).val

theorem label_cast_pairwise {u v : V18} (p : G18.Walk u v)
    (h : (walkLabels realLabel p).Pairwise (· ≤ ·)) :
    (walkLabels roundLabel p).Pairwise (· ≤ ·) := by
  have hmap : walkLabels realLabel p =
      (walkLabels roundLabel p).map (fun r : Round => (r.val : ℝ)) := by
    clear h
    induction p with
    | nil => rfl
    | cons h p ih => simp [walkLabels, realLabel, ih]
  rw [hmap, List.pairwise_map] at h
  exact h.imp (fun hle => by
    exact_mod_cast hle)

theorem good_G18 : GoodLabel G18 realLabel := by
  refine ⟨?_, ?_⟩
  · intro u v h
    simp [realLabel, roundLabel_symm u v h]
  · intro u v p q hp hq hmp hmq
    have hsp := strict_walk_labels p hp (label_cast_pairwise p hmp)
    have hsq := strict_walk_labels q hq (label_cast_pairwise q hmq)
    apply walkLabels_inj
    apply traverse_inj hsp hsq
    rw [traverse_walk, traverse_walk]

open scoped Sym2

def labeledEdge (a : Fin 9 × Round) : G18.edgeSet :=
  ⟨s((a.1,false), step (a.1,false) a.2), ⟨a.2, rfl⟩⟩

theorem labeledEdge_inj : Function.Injective labeledEdge := by
  intro a b h
  have he := congrArg Subtype.val h
  rcases Sym2.eq_iff.mp he with hsame | hswap
  · have h1 : a.1 = b.1 := congrArg (fun x : V18 => x.1) hsame.1
    have h2 : a.2 = b.2 := by
      apply step_round_inj (a.1,false)
      simpa [h1] using hsame.2
    exact Prod.ext h1 h2
  · have impossible := congrArg Prod.snd hswap.1
    simp [step] at impossible

theorem edge_count_lower : 36 ≤ Nat.card G18.edgeSet := by
  have h := Nat.card_le_card_of_injective labeledEdge labeledEdge_inj
  simpa using h

theorem b18 : binaryWeight (Fintype.card V18) = 35 := by decide +kernel

theorem counterexample :
    ∃ (G : SimpleGraph V18) (ell : V18 → V18 → ℝ),
      GoodLabel G ell ∧ binaryWeight (Fintype.card V18) < Nat.card G.edgeSet := by
  exact ⟨G18, realLabel, good_G18, by rw [b18]; exact lt_of_lt_of_le (by decide) edge_count_lower⟩

theorem not_popcount_upper : ¬PopcountUpper := by
  intro h
  have hu := h V18 G18 realLabel good_G18
  rw [b18] at hu
  have he := edge_count_lower
  omega

#print axioms not_popcount_upper

end UniquePathLabel


namespace UniquePathLabel

def advance (z : ℕ × Bool) (r : ℕ) : ℕ × Bool :=
  (2^r - 1 - z.1, !z.2)

def offsets (rs : List ℕ) : ℕ × Bool := rs.foldl advance (0,false)

@[simp] theorem offsets_nil : offsets [] = (0,false) := rfl

@[simp] theorem offsets_snoc (rs : List ℕ) (r : ℕ) :
    offsets (rs ++ [r]) = advance (offsets rs) r := by
  simp [offsets, List.foldl_append]

theorem split_round {rs : List ℕ} {j : ℕ}
    (hs : rs.Pairwise (· < ·)) (hb : ∀ r ∈ rs, r < j+1) :
    (∀ r ∈ rs, r < j) ∨
      ∃ ts, rs = ts ++ [j] ∧ ts.Pairwise (· < ·) ∧ ∀ r ∈ ts, r < j := by
  induction rs using List.reverseRecOn with
  | nil => exact Or.inl (by simp)
  | append_singleton l a ih =>
      rw [List.pairwise_append] at hs
      have ha := hb a (by simp)
      have hl : ∀ r ∈ l, r < a := fun r hr => hs.2.2 r hr a (by simp)
      by_cases he : a = j
      · subst a
        exact Or.inr ⟨l, rfl, hs.1, hl⟩
      · apply Or.inl
        intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · have := hl r hr
          omega
        · simp at hr
          omega

theorem only_empty {rs : List ℕ} (h : ∀ r ∈ rs, r < 0) : rs = [] := by
  cases rs with
  | nil => rfl
  | cons r rs => have := h r (by simp); omega

theorem offset_bound (j : ℕ) (rs : List ℕ) (hs : rs.Pairwise (· < ·))
    (hb : ∀ r ∈ rs, r < j+1) : (offsets rs).1 < 2^j := by
  induction j generalizing rs with
  | zero =>
      rcases split_round hs hb with h | ⟨ts,rfl,_,h⟩
      · rw [only_empty h]; decide
      · rw [only_empty h]; decide
  | succ j ih =>
      rcases split_round hs hb with h | ⟨ts,rfl,hst,h⟩
      · have hh := ih rs hs h
        rw [Nat.pow_succ]
        omega
      · rw [offsets_snoc]
        simp only [advance]
        have hh := ih ts hst h
        rw [Nat.pow_succ]
        omega

theorem offsets_injective (j : ℕ) (rs ts : List ℕ)
    (hr : rs.Pairwise (· < ·)) (ht : ts.Pairwise (· < ·))
    (hbr : ∀ r ∈ rs, r < j+1) (hbt : ∀ r ∈ ts, r < j+1)
    (he : offsets rs = offsets ts) : rs = ts := by
  induction j generalizing rs ts with
  | zero =>
      rcases split_round hr hbr with h | ⟨xs,rfl,_,h⟩ <;>
      rcases split_round ht hbt with h' | ⟨ys,rfl,_,h'⟩
      · rw [only_empty h, only_empty h']
      · rw [only_empty h, only_empty h'] at he
        contradiction
      · rw [only_empty h, only_empty h'] at he
        contradiction
      · rw [only_empty h, only_empty h']
  | succ j ih =>
      rcases split_round hr hbr with h | ⟨xs,rfl,hxs,h⟩ <;>
      rcases split_round ht hbt with h' | ⟨ys,rfl,hys,h'⟩
      · exact ih rs ts hr ht h h' he
      · have hrb := offset_bound j rs hr h
        have hyb := offset_bound j ys hys h'
        rw [offsets_snoc] at he
        have he' := congrArg Prod.fst he
        simp only [advance, Nat.pow_succ] at he'
        omega
      · have hxb := offset_bound j xs hxs h
        have htb := offset_bound j ts ht h'
        rw [offsets_snoc] at he
        have he' := congrArg Prod.fst he
        simp only [advance, Nat.pow_succ] at he'
        omega
      · rw [offsets_snoc, offsets_snoc] at he
        have hxb := offset_bound j xs hxs h
        have hyb := offset_bound j ys hys h'
        have he' := congrArg Prod.fst he
        have heb := congrArg Prod.snd he
        simp only [advance, Nat.pow_succ] at he'
        simp only [advance] at heb
        have hov : offsets xs = offsets ys := Prod.ext (by omega) (by simpa using congrArg (! ·) heb)
        rw [ih xs ys hxs hys h h' hov]

#print axioms offsets_injective
end UniquePathLabel


namespace UniquePathLabel

abbrev GV (m : ℕ) := ZMod m × Bool

def gshift (m r : ℕ) : ZMod m := ((2^r - 1 : ℕ) : ZMod m)

def gstep {m : ℕ} (u : GV m) (r : ℕ) : GV m :=
  if u.2 then (u.1 - gshift m r,false) else (u.1 + gshift m r,true)

theorem gstep_involutive {m : ℕ} (u : GV m) (r : ℕ) : gstep (gstep u r) r = u := by
  rcases u with ⟨x,b⟩
  cases b <;> simp [gstep]

theorem gstep_ne {m : ℕ} (u : GV m) (r : ℕ) : gstep u r ≠ u := by
  rcases u with ⟨x,b⟩
  cases b <;> simp [gstep]

theorem mod_cast_inj {m a b : ℕ} (ha : a < m) (hb : b < m)
    (h : (a:ZMod m) = b) : a = b := by
  have hv := congrArg ZMod.val h
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hv

theorem gshift_lt {m j r : ℕ} (hm : 2^j ≤ m) (hr : r < j+1) : 2^r-1 < m := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r ≤ j)
  have hp := Nat.one_le_pow r 2 (by decide)
  omega

theorem gstep_round_inj {m j r s : ℕ} (hm : 2^j ≤ m) (hr : r < j+1) (hs : s < j+1)
    (u : GV m) (h : gstep u r = gstep u s) : r = s := by
  rcases u with ⟨x,b⟩
  have hh : gshift m r = gshift m s := by
    cases b <;> simpa [gstep] using congrArg Prod.fst h
  have hv := mod_cast_inj (gshift_lt hm hr) (gshift_lt hm hs) hh
  have hp := Nat.one_le_pow r 2 (by decide)
  have hq := Nat.one_le_pow s 2 (by decide)
  by_contra he
  rcases lt_or_gt_of_ne he with hlt|hlt
  · have := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
    omega
  · have := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
    omega

def encode {m : ℕ} (u : GV m) (z : ℕ × Bool) : GV m :=
  let b := if z.2 then !u.2 else u.2
  (if b then u.1 + (z.1 : ZMod m) else u.1 - (z.1 : ZMod m), b)

theorem encode_zero {m : ℕ} (u : GV m) : encode u (0,false) = u := by
  rcases u with ⟨x,b⟩
  cases b <;> simp [encode]

theorem encode_step {m : ℕ} (u : GV m) (z : ℕ × Bool) (r : ℕ)
    (h : z.1 ≤ 2^r-1) : encode u (advance z r) = gstep (encode u z) r := by
  rcases u with ⟨x,b⟩
  rcases z with ⟨t,c⟩
  simp only at h
  cases b <;> cases c <;> simp [advance, encode, gstep, gshift, Nat.cast_sub h] <;> ring

theorem encode_inj {m : ℕ} (u : GV m) (z w : ℕ × Bool) (hz : z.1 < m) (hw : w.1 < m)
    (h : encode u z = encode u w) : z = w := by
  rcases u with ⟨x,b⟩
  rcases z with ⟨t,c⟩
  rcases w with ⟨s,e⟩
  cases b <;> cases c <;> cases e <;> simp [encode] at h <;>
    exact Prod.ext (mod_cast_inj hz hw h) rfl

def gtraverse {m : ℕ} (u : GV m) (rs : List ℕ) : GV m := rs.foldl gstep u

theorem gtraverse_encode {m : ℕ} (u : GV m) (rs : List ℕ)
    (h : rs.Pairwise (· < ·)) : gtraverse u rs = encode u (offsets rs) := by
  induction rs using List.reverseRecOn with
  | nil => exact (encode_zero u).symm
  | append_singleton l r ih =>
      have hp := List.pairwise_append.mp h
      have hlt : ∀ t ∈ l, t < r := fun t ht => hp.2.2 t ht r (by simp)
      have hb : (offsets l).1 ≤ 2^r-1 := by
        cases r with
        | zero => rw [only_empty hlt]; decide
        | succ r =>
            have hh := offset_bound r l hp.1 hlt
            rw [Nat.pow_succ]
            omega
      rw [offsets_snoc, encode_step u _ r hb]
      simp [gtraverse, List.foldl_append, ← ih hp.1]

theorem gtraverse_inj {m j : ℕ} (hm : 2^j ≤ m) (u : GV m) {rs ts : List ℕ}
    (hr : rs.Pairwise (· < ·)) (ht : ts.Pairwise (· < ·))
    (hbr : ∀ r ∈ rs, r < j+1) (hbt : ∀ r ∈ ts, r < j+1)
    (h : gtraverse u rs = gtraverse u ts) : rs = ts := by
  rw [gtraverse_encode u rs hr, gtraverse_encode u ts ht] at h
  exact offsets_injective j rs ts hr ht hbr hbt
    (encode_inj u _ _ (lt_of_lt_of_le (offset_bound j rs hr hbr) hm)
        (lt_of_lt_of_le (offset_bound j ts ht hbt) hm) h)

#print axioms gtraverse_inj
end UniquePathLabel


namespace UniquePathLabel

open SimpleGraph
open scoped Sym2

def cyclicGraph (m j : ℕ) : SimpleGraph (GV m) where
  Adj u v := ∃ r : ℕ, r < j+1 ∧ gstep u r = v
  symm := ⟨by
    intro u v h
    obtain ⟨r,hr,rfl⟩ := h
    exact ⟨r,hr,gstep_involutive u r⟩⟩
  loopless := ⟨by
    intro u h
    obtain ⟨r,_,he⟩ := h
    exact gstep_ne u r he⟩

noncomputable def gLabel {m j : ℕ} (u v : GV m) : ℕ := by
  classical
  exact if h : (cyclicGraph m j).Adj u v then Classical.choose h else 0

theorem gLabel_lt {m j : ℕ} {u v : GV m} (h : (cyclicGraph m j).Adj u v) :
    gLabel (j:=j) u v < j+1 := by
  simpa [gLabel, h] using (Classical.choose_spec h).1

theorem gLabel_step {m j : ℕ} {u v : GV m} (h : (cyclicGraph m j).Adj u v) :
    gstep u (gLabel (j:=j) u v) = v := by
  simpa [gLabel, h] using (Classical.choose_spec h).2

theorem gLabel_symm {m j : ℕ} (hm : 2^j ≤ m) {u v : GV m} (h : (cyclicGraph m j).Adj u v) :
    gLabel (j:=j) u v = gLabel (j:=j) v u := by
  apply gstep_round_inj hm (gLabel_lt h) (gLabel_lt h.symm) u
  rw [gLabel_step h]
  have he := gstep_involutive v (gLabel (j:=j) v u)
  rw [gLabel_step h.symm] at he
  exact he.symm

theorem gLabel_bound {m j : ℕ} {u v : GV m} (p : (cyclicGraph m j).Walk u v) :
    ∀ r ∈ walkLabels (gLabel (j:=j)) p, r < j+1 := by
  induction p with
  | nil => simp [walkLabels]
  | cons h p ih =>
      intro r hr
      rcases List.mem_cons.mp hr with hr|hr
      · subst r; exact gLabel_lt h
      · exact ih r hr

theorem gtraverse_walk {m j : ℕ} {u v : GV m} (p : (cyclicGraph m j).Walk u v) :
    gtraverse u (walkLabels (gLabel (j:=j)) p) = v := by
  induction p with
  | nil => rfl
  | @cons u w v h p ih =>
      change gtraverse (gstep u (gLabel (j:=j) u w)) (walkLabels _ p) = v
      rw [gLabel_step h]
      exact ih

theorem gconsecutive_ne {m j : ℕ} {u w v : GV m} (h : (cyclicGraph m j).Adj u w)
    (h' : (cyclicGraph m j).Adj w v) (hn : u ≠ v) :
    gLabel (j:=j) u w ≠ gLabel (j:=j) w v := by
  intro he
  have h1 := gLabel_step h
  have h2 := gLabel_step h'
  have h3 := gstep_involutive u (gLabel (j:=j) u w)
  rw [h1, he, h2] at h3
  exact hn h3.symm

theorem gstrict_walk_labels {m j : ℕ} {u v : GV m} (p : (cyclicGraph m j).Walk u v)
    (hp : p.IsPath) (hmono : (walkLabels (gLabel (j:=j)) p).Pairwise (· ≤ ·)) :
    (walkLabels (gLabel (j:=j)) p).Pairwise (· < ·) := by
  induction p with
  | nil => simp [walkLabels]
  | @cons u w v h p ih =>
      have hcons : (gLabel (j:=j) u w :: walkLabels (gLabel (j:=j)) p).Pairwise (· ≤ ·) := hmono
      have ht := ih hp.of_cons (List.pairwise_cons.mp hcons).2
      change (gLabel (j:=j) u w :: walkLabels (gLabel (j:=j)) p).Pairwise (· < ·)
      refine List.pairwise_cons.mpr ⟨?_, ht⟩
      intro a ha
      cases p with
      | nil => simp [walkLabels] at ha
      | @cons w' z v' h' p' =>
          have hneq : u ≠ z := by
            intro he
            have hn := (Walk.cons_isPath_iff _ _).1 hp
            apply hn.2
            simp [he]
          have hlt : gLabel (j:=j) u w < gLabel (j:=j) w z := by
            exact lt_of_le_of_ne ((List.pairwise_cons.mp hcons).1 _
              (by simp [walkLabels])) (gconsecutive_ne h h' hneq)
          change a ∈ gLabel (j:=j) w z :: walkLabels (gLabel (j:=j)) p' at ha
          rcases List.mem_cons.mp ha with he | hrest
          · simpa [he] using hlt
          · exact lt_trans hlt ((List.pairwise_cons.mp ht).1 _ hrest)

theorem gwalkLabels_inj {m j : ℕ} {u v : GV m} (p q : (cyclicGraph m j).Walk u v)
    (he : walkLabels (gLabel (j:=j)) p = walkLabels (gLabel (j:=j)) q) : p = q := by
  induction p with
  | nil =>
      cases q with
      | nil => rfl
      | cons h q => simp [walkLabels] at he
  | @cons u w v h p ih =>
      cases q with
      | nil => simp [walkLabels] at he
      | @cons u' w' v' h' q =>
          have hs : gLabel (j:=j) u w = gLabel (j:=j) u w' ∧
              walkLabels (gLabel (j:=j)) p = walkLabels (gLabel (j:=j)) q := by
            exact List.cons.inj he
          have hw : w = w' := by
            rw [← gLabel_step h, ← gLabel_step h', hs.1]
          subst w'
          have hq := ih q hs.2
          subst q
          rfl

noncomputable def grealLabel {m j : ℕ} (u v : GV m) : ℝ := gLabel (j:=j) u v

theorem glabel_cast_pairwise {m j : ℕ} {u v : GV m} (p : (cyclicGraph m j).Walk u v)
    (h : (walkLabels (grealLabel (j:=j)) p).Pairwise (· ≤ ·)) :
    (walkLabels (gLabel (j:=j)) p).Pairwise (· ≤ ·) := by
  have hmap : walkLabels (grealLabel (j:=j)) p =
      (walkLabels (gLabel (j:=j)) p).map (fun r : ℕ => (r : ℝ)) := by
    clear h
    induction p with
    | nil => rfl
    | cons h p ih => simp [walkLabels, grealLabel, ih]
  rw [hmap, List.pairwise_map] at h
  exact h.imp (fun hle => by exact_mod_cast hle)

theorem good_cyclicGraph {m j : ℕ} (hm : 2^j ≤ m) :
    GoodLabel (cyclicGraph m j) (grealLabel (j:=j)) := by
  refine ⟨?_, ?_⟩
  · intro u v h
    simp [grealLabel, gLabel_symm hm h]
  · intro u v p q hp hq hmp hmq
    have hsp := gstrict_walk_labels p hp (glabel_cast_pairwise p hmp)
    have hsq := gstrict_walk_labels q hq (glabel_cast_pairwise q hmq)
    apply gwalkLabels_inj
    apply gtraverse_inj hm u hsp hsq (gLabel_bound p) (gLabel_bound q)
    rw [gtraverse_walk, gtraverse_walk]

def glabeledEdge {m j : ℕ} (a : ZMod m × Fin (j+1)) : (cyclicGraph m j).edgeSet :=
  ⟨s((a.1,false), gstep (a.1,false) a.2.val), ⟨a.2.val,a.2.isLt,rfl⟩⟩

theorem glabeledEdge_inj {m j : ℕ} (hm : 2^j ≤ m) :
    Function.Injective (glabeledEdge (m:=m) (j:=j)) := by
  intro a b h
  have he := congrArg Subtype.val h
  rcases Sym2.eq_iff.mp he with hsame | hswap
  · have h1 : a.1 = b.1 := congrArg (fun x : GV m => x.1) hsame.1
    have h2 : a.2 = b.2 := by
      apply Fin.ext
      apply gstep_round_inj hm a.2.isLt b.2.isLt (a.1,false)
      simpa [h1] using hsame.2
    exact Prod.ext h1 h2
  · have impossible := congrArg Prod.snd hswap.1
    simp [gstep] at impossible

theorem cyclic_edge_lower {m j : ℕ} [NeZero m] (hm : 2^j ≤ m) :
    m*(j+1) ≤ Nat.card (cyclicGraph m j).edgeSet := by
  have h := Nat.card_le_card_of_injective _ (glabeledEdge_inj hm)
  simpa [Nat.card_eq_fintype_card, ZMod.card] using h

#print axioms good_cyclicGraph
#print axioms cyclic_edge_lower
end UniquePathLabel


namespace UniquePathLabel

open scoped BigOperators

theorem count_one_eq_sum (l : List ℕ) (h : ∀ n ∈ l, n < 2) : l.count 1 = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      have ha := h a (by simp)
      have hl : ∀ n ∈ l, n < 2 := fun n hn => h n (by simp [hn])
      have hi := ih hl
      rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;>
        simp [hi, Nat.add_comm]

theorem binary_pow_weight (j : ℕ) :
    binaryWeight (2^(j+1)) = (j+1)*2^j := by
  unfold binaryWeight
  simp_rw [count_one_eq_sum _ (fun _ hn => Nat.digits_lt_base (by decide) hn)]
  rw [Nat.sum_sum_digits_eq (by decide : 1 < 2)]
  simp

theorem popcount_pow (j : ℕ) : (Nat.digits 2 (2^j)).count 1 = 1 := by
  have h := @Nat.digits_base_pow_mul 2 j 1 (by decide) (by decide)
  rw [Nat.mul_one] at h
  rw [h, List.count_append]
  simp [List.count_replicate]

theorem popcount_pow_succ_one (j : ℕ) : (Nat.digits 2 (2^(j+1)+1)).count 1 = 2 := by
  have h := Nat.digits_add 2 (by decide) 1 (2^j) (by decide) (Or.inl (by decide))
  have he : 2^(j+1)+1=1+2*2^j := by rw [Nat.pow_succ]; omega
  rw [he,h]
  rw [List.count_cons_self, popcount_pow]

theorem binary_pow_plus_two (j : ℕ) :
    binaryWeight (2^(j+1)+2) = (j+1)*2^j+3 := by
  have h : ∀ n, binaryWeight (n+1)=binaryWeight n+(Nat.digits 2 n).count 1 := by
    intro n
    unfold binaryWeight
    rw [Finset.sum_range_succ]
  rw [show 2^(j+1)+2=2^(j+1)+1+1 by omega,h,h,
    binary_pow_weight,popcount_pow,popcount_pow_succ_one]

theorem cyclic_unbounded_gap (j : ℕ) (hj : 3 ≤ j) :
    ∃ (G : SimpleGraph (GV (2^j+1))) (ell : GV (2^j+1) → GV (2^j+1) → ℝ),
      GoodLabel G ell ∧
      binaryWeight (Fintype.card (GV (2^j+1)))+(j-2) ≤ Nat.card G.edgeSet := by
  have : NeZero (2^j+1) := ⟨Nat.succ_ne_zero _⟩
  refine ⟨cyclicGraph (2^j+1) j,grealLabel (j:=j),good_cyclicGraph (by omega),?_⟩
  have h := cyclic_edge_lower (m:=2^j+1) (j:=j) (by omega)
  have hc : Fintype.card (GV (2^j+1)) = 2^(j+1)+2 := by
    simp [GV, Fintype.card_prod, ZMod.card, Nat.pow_succ]
    omega
  rw [hc,binary_pow_plus_two]
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2^j) (j+1)] at h
  omega

#print axioms cyclic_unbounded_gap
end UniquePathLabel


namespace UniquePathLabel

theorem pc_even (n : ℕ) : (Nat.digits 2 (2*n)).count 1 = (Nat.digits 2 n).count 1 := by
  by_cases h : n=0
  · subst n; decide
  · have he := Nat.digits_add 2 (by decide) 0 n (by decide) (Or.inr h)
    rw [Nat.zero_add] at he
    rw [he,List.count_cons]
    simp

theorem pc_odd (n : ℕ) : (Nat.digits 2 (2*n+1)).count 1 = (Nat.digits 2 n).count 1+1 := by
  have he := Nat.digits_add 2 (by decide) 1 n (by decide) (Or.inl (by decide))
  rw [Nat.add_comm] at he
  rw [he,List.count_cons_self]

theorem binary_succ (n : ℕ) : binaryWeight (n+1)=binaryWeight n+(Nat.digits 2 n).count 1 := by
  unfold binaryWeight
  rw [Finset.sum_range_succ]

theorem binary_double (n : ℕ) : binaryWeight (2*n)=2*binaryWeight n+n := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [show 2*(n+1)=2*n+1+1 by omega, binary_succ,binary_succ,ih,pc_even,pc_odd,binary_succ]
      omega

theorem binary_linear_gap (t : ℕ) :
    binaryWeight (18*2^t)+2^t = (9*2^t)*(t+4) := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
      rw [Nat.pow_succ, show 18*(2^t*2)=2*(18*2^t) by ring,binary_double]
      rw [show t.succ+4=t+4+1 by omega]
      calc
        2*binaryWeight (18*2^t)+18*2^t+2^t*2
            = 2*(binaryWeight (18*2^t)+2^t)+18*2^t := by ring
        _ = (9*(2^t*2))*(t+4+1) := by rw [ih]; ring

theorem cyclic_linear_gap (t : ℕ) :
    ∃ (G : SimpleGraph (GV (9*2^t))) (ell : GV (9*2^t) → GV (9*2^t) → ℝ),
      GoodLabel G ell ∧
      binaryWeight (Fintype.card (GV (9*2^t)))+2^t ≤ Nat.card G.edgeSet := by
  have hmpos : 0<9*2^t := by positivity
  have : NeZero (9*2^t) := ⟨Nat.ne_of_gt hmpos⟩
  have hm : 2^(t+3) ≤ 9*2^t := by
    rw [pow_add]
    norm_num
    omega
  refine ⟨cyclicGraph (9*2^t) (t+3),grealLabel (j:=t+3),good_cyclicGraph hm,?_⟩
  have h := cyclic_edge_lower (m:=9*2^t) (j:=t+3) hm
  have hc : Fintype.card (GV (9*2^t)) = 18*2^t := by
    simp [GV,Fintype.card_prod,ZMod.card]
    ring
  rw [hc,binary_linear_gap]
  exact h

#print axioms cyclic_linear_gap
end UniquePathLabel
