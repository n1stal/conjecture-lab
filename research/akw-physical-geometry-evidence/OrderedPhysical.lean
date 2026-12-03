import CutDown
import PhysicalEquivalence
open AKW
open scoped BigOperators
noncomputable section
namespace HildebrandPhysical

/-- Invariance of the all-assignment criterion under any spectral label identification. -/
theorem permAPPT_congr {m k : ℕ} {I J : Type*} (e : I ≃ J) (x : J → ℝ) :
    permAPPT (m:=m) (k:=k) (fun i => x (e i)) ↔ permAPPT (m:=m) (k:=k) x := by
  constructor
  · intro h σ v
    simpa only [Equiv.trans_apply,Equiv.apply_symm_apply] using h (σ.trans e.symm) v
  · intro h σ v
    exact h (σ.trans e) v

/-- Sortedness is in the spectral order head, middle, tail, not the sum-type numbering. -/
structure SpectralOrder {m k : ℕ} (x : Split m k → ℝ) : Prop where
  heads : Antitone (fun i : Head m => x (headLabel i))
  middle : Antitone (fun i : Fin k => x (.inr i))
  tails : Antitone (fun i : Tail m => x (tailLabel i))
  headTail : ∀ i j, x (tailLabel j) ≤ x (headLabel i)
  headMiddle : ∀ i j, x (.inr j) ≤ x (headLabel i)
  middleTail : ∀ i j, x (tailLabel j) ≤ x (.inr i)

/-- The rectangle used in the AKW geometry is exactly the sorted, nonnegative, trace-one
physical APPT spectral region, in the original m × n bipartite space. -/
theorem mem_orderedRectangle_iff_physical {m n : ℕ} (hm : 2≤m) (hd : m≤n)
    (e : Fin m × Fin n ≃ Split m (m*(n-m))) (x : Split m (m*(n-m)) → ℝ) :
    x ∈ orderedRectangle m n hm ↔ (∀ i, 0 ≤ x i) ∧ mass x = 1 ∧ SpectralOrder x ∧
       physicalAPPT (fun j => x (e j)) := by
  let lo : Tail m := ⟨0, posslot_pos hm⟩
  let hi : Head m := ⟨Fintype.card (Pair m)-1, by have := pair_pos hm; omega⟩
  have hlo (t : Tail m) : lo ≤ t := by change 0 ≤ t.val; omega
  have hhi (s : Head m) : s ≤ hi := by change s.val ≤ Fintype.card (Pair m)-1; have := s.isLt; omega
  rw [physicalAPPT_iff_permAPPT hd,permAPPT_congr]
  constructor
  · rintro ⟨⟨⟨hn,hh,ht,hhT,hp⟩,hmid,hb⟩,hone⟩
    have hs : SpectralOrder x := ⟨hh,hmid,ht,hhT,
      fun i z => (hb z).2.trans (hh (hhi i)),
      fun z j => (ht (hlo j)).trans (hb z).1⟩
    refine ⟨?_,hone,hs,(full_iff_cut x hs.headTail hs.headMiddle hs.middleTail).mpr hp⟩
    rintro (i|z)
    · exact hn i
    · exact (hn (firstTail hm)).trans (hb z).1
  · rintro ⟨hn,hone,hs,hp⟩
    exact ⟨⟨⟨fun i => hn (.inl i),hs.heads,hs.tails,hs.headTail,
      (full_iff_cut x hs.headTail hs.headMiddle hs.middleTail).mp hp⟩,hs.middle,
      fun z => ⟨hs.middleTail z lo,hs.headMiddle hi z⟩⟩,hone⟩

def forgetEmpty (m : ℕ) : Split m (m*(m-m)) ≃ HT m where
  toFun
    | .inl a => a
    | .inr z => False.elim (by have hz := z.isLt; simp at hz)
  invFun := Sum.inl
  left_inv := by
    rintro (i|z)
    · rfl
    · have hz := z.isLt; simp at hz
  right_inv := fun _ => rfl

/-- The AKW square region has the same literal physical interpretation and no zero slots. -/
theorem mem_orderedSquare_iff_physical {m : ℕ}
    (e : Fin m × Fin m ≃ HT m) (x : HT m → ℝ) :
    x ∈ orderedSquare m ↔ (∀ i, 0 ≤ x i) ∧ mass x = 1 ∧
      Antitone (fun i : Head m => x (.inl i)) ∧ Antitone (fun i : Tail m => x (.inr i)) ∧
      (∀ (i : Head m) (j : Tail m), x (.inr j) ≤ x (.inl i)) ∧ physicalAPPT (fun j => x (e j)) := by
  rw [physicalAPPT_iff_permAPPT (le_refl m),permAPPT_congr,←permAPPT_congr (forgetEmpty m)]
  let y : Split m (m*(m-m)) → ℝ := fun i => x (forgetEmpty m i)
  have hm (z : Fin (m*(m-m))) : False := by have hz := z.isLt; simp at hz
  constructor
  · rintro ⟨⟨hn,hh,ht,hb,hp⟩,hone⟩
    exact ⟨hn,hone,hh,ht,hb,(full_iff_cut y hb (fun _ z => (hm z).elim)
      (fun z _ => (hm z).elim)).mpr hp⟩
  · rintro ⟨hn,hone,hh,ht,hb,hp⟩
    exact ⟨⟨hn,hh,ht,hb,(full_iff_cut y hb (fun _ z => (hm z).elim)
      (fun z _ => (hm z).elim)).mp hp⟩,hone⟩

/-- The required indexing exists canonically up to spectral permutation, without an
implicit cardinality assumption. -/
def rectCoords (m n : ℕ) (hd : m≤n) : Fin m × Fin n ≃ Split m (m*(n-m)) :=
  (Fintype.equivOfCardEq (show Fintype.card (Fin m × Fin n) =
      Fintype.card ((Fin m × Fin m) ⊕ Fin (m*(n-m))) by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_sum]
    rw [← Nat.mul_add,Nat.add_sub_of_le hd])).trans
  ((slotEquiv m (m*(n-m))).symm.trans (blockMap (Fintype.equivFin (Pair m))
    (Fintype.equivFin (PosSlot m))))

def squareCoords (m : ℕ) : Fin m × Fin m ≃ HT m :=
  (rectCoords m m (le_refl m)).trans (forgetEmpty m)

def realPhysicalRectangle (m n : ℕ) (hd : m≤n) : Set (Split m (m*(n-m)) → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ mass x = 1 ∧ SpectralOrder x ∧
    physicalAPPT (fun j => x (rectCoords m n hd j))}

def realPhysicalSquare (m : ℕ) : Set (HT m → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ mass x = 1 ∧
    Antitone (fun i : Head m => x (.inl i)) ∧ Antitone (fun i : Tail m => x (.inr i)) ∧
    (∀ (i : Head m) (j : Tail m), x (.inr j) ≤ x (.inl i)) ∧
    physicalAPPT (fun j => x (squareCoords m j))}

theorem orderedRectangle_eq_realPhysical {m n : ℕ} (hm : 2≤m) (hd : m≤n) :
    orderedRectangle m n hm = realPhysicalRectangle m n hd :=
  Set.ext (mem_orderedRectangle_iff_physical hm hd (rectCoords m n hd))

theorem orderedSquare_eq_realPhysical (m : ℕ) :
    orderedSquare m = realPhysicalSquare m :=
  Set.ext (mem_orderedSquare_iff_physical (squareCoords m))

/-- Original-matrix form of the arbitrary rectangular padding converse asked in AKW Section 5.1. -/
theorem physicalAKW_padding_converse {m n : ℕ} (hm : 2≤m) (hd : m≤n)
    {x : Split m (m*(n-m)) → ℝ} (hx : x ∈ realPhysicalRectangle m n hd)
    (he : normed (core x) ∈ (realPhysicalSquare m).extremePoints ℝ)
    (hfill : ∀ j, mid x j = core x (lastHead hm) ∨ mid x j = core x (firstTail hm)) :
    x ∈ (realPhysicalRectangle m n hd).extremePoints ℝ := by
  rw [← orderedRectangle_eq_realPhysical hm hd] at hx ⊢
  rw [← orderedSquare_eq_realPhysical] at he
  exact orderedHildebrand_padding_converse hm hd hx he hfill

#print axioms physicalAKW_padding_converse
#print axioms mem_orderedRectangle_iff_physical
#print axioms mem_orderedSquare_iff_physical
end HildebrandPhysical
end


