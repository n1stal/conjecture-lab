module
public import SSCycleAtoms
public import SSCycleCodeBase

@[expose] public section
namespace SSGraphIntersections.UnionCounterexample
open Finset
open scoped Classical

/-- Distinct even cycle lengths, with disjoint length ranges across
the doubling scales. -/
def cycleLen (q:ℕ) (j:Fin (cycleSlots q)) : ℕ := 2*(cycleSlots q+j.val+4)

lemma cycleSlots_pos (q:ℕ) : 0<cycleSlots q := by
  unfold cycleSlots cycleL
  positivity

lemma cycleLen_ge_three (q:ℕ) (j:Fin (cycleSlots q)) : 3≤cycleLen q j := by
  unfold cycleLen
  omega

lemma cycleLen_even (q:ℕ) (j:Fin (cycleSlots q)) : Even (cycleLen q j) := by
  exact ⟨cycleSlots q+j.val+4,by unfold cycleLen;omega⟩

lemma cycleLen_inj (q:ℕ) : Function.Injective (cycleLen q) := by
  intro i j h
  apply Fin.ext
  unfold cycleLen at h
  omega

lemma cycleSlots_double_le {q r:ℕ} (h:q<r) : 2*cycleSlots q≤cycleSlots r := by
  unfold cycleSlots cycleL
  have hpow : 2^(q+1)≤2^r := Nat.pow_le_pow_right (by decide) h
  have hh:=Nat.mul_le_mul_left (4096*4) hpow
  rw [pow_succ] at hh
  nlinarith

lemma cycleLen_scale_unique {q r:ℕ} {i:Fin (cycleSlots q)} {j:Fin (cycleSlots r)}
    (h:cycleLen q i=cycleLen r j) : q=r := by
  by_contra hn
  have hi:=i.isLt
  have hj:=j.isLt
  unfold cycleLen at h
  rcases lt_or_gt_of_ne hn with hqr|hrq
  · have hh:=cycleSlots_double_le hqr
    omega
  · have hh:=cycleSlots_double_le hrq
    omega

/-- A literal union of one or two simple cycles of each prescribed
length, no other edges, after disregarding isolated host vertices.
This uses actual connected 2-regular cycle subgraphs, not a row-size proxy. -/
def CycleShape {s n:ℕ} (ell:Fin s→ℕ) (T:Finset (Fin s)) (G:Graph n) : Prop :=
  Valid G ∧ DegTwo G ∧ CycleCovered G ∧
    (∀j,(cycleAtomsAt G (ell j)).card=(if j∈T then 2 else 1)) ∧
    (∀C∈cycleAtoms G,∃j,(osupp C).card=ell j)

/-- A fixed color class of such literal even-cycle graph shapes. -/
def CycleAllowed (A:∀q,Fin (cycleN q)→Finset (Fin (cycleSlots q)))
    (col:∀q,Edge (cycleN q)→Bool) (b:Bool) {n:ℕ} (G:Graph n) : Prop :=
  ∃ q, ∃ i j : Fin (cycleN q),i≠j∧col q (edge i j)=b∧
    CycleShape (cycleLen q) (label (A q) i j) G

lemma cycleShape_count_pos {s n:ℕ} {ell:Fin s→ℕ} {T:Finset (Fin s)} {G:Graph n}
    (h:CycleShape ell T G) (j:Fin s) : (cycleAtomsAt G (ell j)).Nonempty := by
  apply card_pos.mp
  rw [h.2.2.2.1 j]
  split_ifs <;> decide

lemma cycleAllowed_nonempty {A:∀q,Fin (cycleN q)→Finset (Fin (cycleSlots q))}
    {col:∀q,Edge (cycleN q)→Bool} {b:Bool} {n:ℕ} {G:Graph n}
    (h:CycleAllowed A col b G) : (cycleAtoms G).Nonempty := by
  obtain ⟨q,i,j,hij,hcol,hshape⟩:=h
  let k:Fin (cycleSlots q):=⟨0,cycleSlots_pos q⟩
  obtain ⟨C,hC⟩:=cycleShape_count_pos hshape k
  exact ⟨C,(mem_filter.mp hC).1⟩

end SSGraphIntersections.UnionCounterexample
