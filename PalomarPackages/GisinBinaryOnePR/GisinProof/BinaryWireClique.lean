module
public import GisinProof.PRRawWire
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section

open scoped BigOperators
namespace BinaryOnePR
open AllPartialPR
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

/-- These are exactly the ten pairs of effective local one-PR wirings
which give perfect synchrony at the same input. -/
abbrev SyncCode := Fin 10

def leftCode (c : SyncCode) : Wire :=
  match c.val with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 3 | 5 => 3
  | 6 => 4 | 7 => 4 | 8 => 5 | _ => 5

def rightCode (c : SyncCode) : Wire :=
  match c.val with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 5
  | 6 => 2 | 7 => 5 | 8 => 3 | _ => 4

def exclusive (a b c d : Wire) : Prop :=
  count a d true true=0 ∧ count c b true true=0

instance (a b c d : Wire) : Decidable (exclusive a b c d) :=
  inferInstanceAs (Decidable (count a d true true=0 ∧ count c b true true=0))

theorem sync_code :
    ∀ a b : Wire, neqCount a b=0 →
      ∃ c : SyncCode, leftCode c=a ∧ rightCode c=b := by decide +kernel

theorem sync_marginal (a b : Wire) :
    neqCount a b=0 → count a b true true=plusCount a := by
  fin_cases a <;> fin_cases b <;> decide

/-- The checked pair and triple tables are only 10² and 10³ entries;
this is the elementary finite PR-wiring obstruction, not a solver. -/
theorem coded_pair :
    ∀ c d : SyncCode,
      exclusive (leftCode c) (rightCode c) (leftCode d) (rightCode d) →
      plusCount (leftCode c)+plusCount (leftCode d)≤2 := by decide +kernel

theorem coded_triple :
    ∀ c d e : SyncCode,
      exclusive (leftCode c) (rightCode c) (leftCode d) (rightCode d) →
      exclusive (leftCode c) (rightCode c) (leftCode e) (rightCode e) →
      exclusive (leftCode d) (rightCode d) (leftCode e) (rightCode e) →
      plusCount (leftCode c)+plusCount (leftCode d)+plusCount (leftCode e)≤2 := by decide +kernel

theorem sync_pair (a b c d : Wire)
    (hs:neqCount a b=0) (ht:neqCount c d=0) (he:exclusive a b c d) :
    plusCount a+plusCount c≤2 := by
  obtain ⟨i,hi,hj⟩ := sync_code a b hs
  obtain ⟨j,hk,hl⟩ := sync_code c d ht
  have hh := coded_pair i j (by simpa only [hi,hj,hk,hl] using he)
  simpa only [hi,hj,hk,hl] using hh

theorem sync_triple (a b c d e f : Wire)
    (hs:neqCount a b=0) (ht:neqCount c d=0) (hu:neqCount e f=0)
    (he:exclusive a b c d) (hf:exclusive a b e f) (hg:exclusive c d e f) :
    plusCount a+plusCount c+plusCount e≤2 := by
  obtain ⟨i,hi,hj⟩ := sync_code a b hs
  obtain ⟨j,hk,hl⟩ := sync_code c d ht
  obtain ⟨k,hm,hn⟩ := sync_code e f hu
  have hh := coded_triple i j k
    (by simpa only [hi,hj,hk,hl] using he)
    (by simpa only [hi,hj,hm,hn] using hf)
    (by simpa only [hk,hl,hm,hn] using hg)
  simpa only [hi,hj,hk,hl,hm,hn] using hh

/-- Pairwise and triplewise bounds imply the full finite clique bound.
The point is that a nonzero integer weight below two equals one. -/
theorem integer_clique_bound {X : Type} (S : Finset X) (w : X→ℤ)
    (hb:∀ x∈S,0≤w x∧w x≤2)
    (hp:∀ x∈S,∀ y∈S,x≠y→w x+w y≤2)
    (ht:∀ x∈S,∀ y∈S,∀ z∈S,x≠y→x≠z→y≠z→w x+w y+w z≤2) :
    (∑ x∈S,w x)≤2 := by
  classical
  by_cases h2 : ∃ x∈S,w x=2
  · obtain ⟨x,hx,hw⟩ := h2
    rw [Finset.sum_eq_single_of_mem x hx]
    · omega
    · intro y hy hne
      have hxy := hp x hx y hy (Ne.symm hne)
      have hyb := hb y hy
      omega
  · have h1 : ∀ x∈S,w x≤1 := by
      intro x hx
      have hh := hb x hx
      have hn : w x ≠ 2 := fun he => h2 ⟨x,hx,he⟩
      omega
    let T := S.filter (fun x => w x=1)
    have hT : T.card≤2 := by
      by_contra hnot
      obtain ⟨a,ha,b,hbb,c,hc,hab,hac,hbc⟩ :=
        Finset.two_lt_card.mp (Nat.lt_of_not_ge hnot)
      have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hbb
      have hc' := Finset.mem_filter.mp hc
      have hh := ht a ha'.1 b hb'.1 c hc'.1 hab hac hbc
      omega
    calc
      (∑ x∈S,w x) = ∑ x∈T,w x := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro x hx hn
        have hnon := (hb x hx).1
        have hl := h1 x hx
        have hne : w x≠1 := fun he => hn (Finset.mem_filter.mpr ⟨hx,he⟩)
        omega
      _ = ∑ x∈T,(1:ℤ) := by
        apply Finset.sum_congr rfl
        intro x hx
        exact (Finset.mem_filter.mp hx).2
      _ = (T.card:ℤ) := by simp
      _ ≤ 2 := by exact_mod_cast hT

theorem wire_clique_bound {X : Type} (S : Finset X) (a b : X→Wire)
    (hs:∀ x∈S,neqCount (a x) (b x)=0)
    (he:∀ x∈S,∀ y∈S,x≠y→exclusive (a x) (b x) (a y) (b y)) :
    (∑ x∈S,(plusCount (a x):ℤ))≤2 := by
  apply integer_clique_bound
  · intro x hx
    have h := plus_le_two (a x)
    omega
  · intro x hx y hy hxy
    exact_mod_cast sync_pair _ _ _ _ (hs x hx) (hs y hy) (he x hx y hy hxy)
  · intro x hx y hy z hz hxy hxz hyz
    exact_mod_cast sync_triple _ _ _ _ _ _ (hs x hx) (hs y hy) (hs z hz)
      (he x hx y hy hxy) (he x hx z hz hxz) (he y hy z hz hyz)

#print axioms wire_clique_bound
end BinaryOnePR
