module
public import NPBlockCover
@[expose] public section
namespace PureMulti
open Matrix
noncomputable section
variable {K:Type*} [Field K]

def blockRestriction (A : Fin 9→Matrix (Fin 6) (Fin 2) K) (S:Finset (Fin 9)) : Matrix (Fin 6) (S×Fin 2) K :=
  fun a ib => A ib.1 a ib.2

def blockTriple (A : Fin 9→Matrix (Fin 6) (Fin 2) K) (i j k : Fin 9) : Matrix (Fin 6) (Fin 6) K :=
  fun a c => A (npTripleChoice i j k (npTripleIndex c).1) a (npTripleIndex c).2


theorem tripleChoice_mem (i j k : Fin 9) (c : Fin 6) :
    npTripleChoice i j k (npTripleIndex c).1 ∈ ({i,j,k}:Finset _) := by
  unfold npTripleChoice
  generalize (npTripleIndex c).1 = x
  fin_cases x <;> simp

def tripleEncode (i j _k : Fin 9) (s : Fin 9) (b : Fin 2) : Fin 6 :=
  ⟨2*(if s=i then 0 else if s=j then 1 else 2)+b.val, by
    have hb := b.isLt
    split_ifs <;> omega⟩

theorem tripleEncode_spec (i j k : Fin 9) (s : Fin 9) (hs : s ∈ ({i,j,k}:Finset _)) (b : Fin 2) :
    npTripleChoice i j k (npTripleIndex (tripleEncode i j k s b)).1 = s ∧
      (npTripleIndex (tripleEncode i j k s b)).2 = b := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  unfold tripleEncode
  split <;> rename_i h
  · subst s; fin_cases b <;> simp [npTripleIndex,npTripleChoice]
  · split <;> rename_i h2
    · subst s; fin_cases b <;> simp [npTripleIndex,npTripleChoice]
    · have he : s=k := hs.resolve_left h |>.resolve_left h2
      subst s; fin_cases b <;> simp [npTripleIndex,npTripleChoice]

theorem blockRestriction_rank_mono (A : Fin 9→Matrix (Fin 6) (Fin 2) K) {S T : Finset (Fin 9)} (h : S ⊆ T) :
    (blockRestriction A S).rank ≤ (blockRestriction A T).rank := by
  exact Matrix.rank_submatrix_le (blockRestriction A T) id (fun ib : S × Fin 2 => (⟨ib.1.val,h ib.1.property⟩,ib.2))

theorem blockRestriction_good_subset (A : Fin 9→Matrix (Fin 6) (Fin 2) K) (S : Finset (Fin 9)) (i j k : Fin 9) (_hi : i<j) (_hj : j<k)
    (hg : (blockTriple A i j k).rank = 6) (hs : S ⊆ {i,j,k}) :
    (blockRestriction A S).rank = 2*S.card := by
  let f : S × Fin 2 → Fin 6 := fun ib => tripleEncode i j k ib.1.val ib.2
  have hf : Function.Injective f := by
    intro a b h
    have h₁ := tripleEncode_spec i j k a.1.val (hs a.1.property) a.2
    have h₂ := tripleEncode_spec i j k b.1.val (hs b.1.property) b.2
    change tripleEncode i j k a.1.val a.2 = tripleEncode i j k b.1.val b.2 at h
    rw [h] at h₁
    exact Prod.ext (Subtype.ext (h₁.1.symm.trans h₂.1)) (h₁.2.symm.trans h₂.2)
  have hLI : LinearIndependent K (blockTriple A i j k).col := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    change Fintype.card (Fin 6) = Module.finrank K (Submodule.span K (Set.range (blockTriple A i j k).col))
    rw [←Matrix.rank_eq_finrank_span_cols,hg]
    simp
  have hLi := hLI.comp f hf
  have hcol : (blockTriple A i j k).col ∘ f = (blockRestriction A S).col := by
    funext ib a
    have hp := tripleEncode_spec i j k ib.1.val (hs ib.1.property) ib.2
    change A (npTripleChoice i j k (npTripleIndex (tripleEncode i j k ib.1.val ib.2)).1) a (npTripleIndex (tripleEncode i j k ib.1.val ib.2)).2 = A ib.1.val a ib.2
    rw [hp.1,hp.2]
  rw [hcol] at hLi
  rw [Matrix.rank_eq_finrank_span_cols]
  change Set.finrank K (Set.range (blockRestriction A S).col) = 2*S.card
  rw [←linearIndependent_iff_card_eq_finrank_span.mp hLi]
  simp [Nat.mul_comm]

theorem blockRestriction_contains_good (A : Fin 9→Matrix (Fin 6) (Fin 2) K) (S : Finset (Fin 9)) (i j k : Fin 9) (hi : i<j) (hj : j<k)
    (hg : (blockTriple A i j k).rank = 6) (hs : {i,j,k} ⊆ S) :
    (blockRestriction A S).rank = 6 := by
  apply le_antisymm
  · exact (Matrix.rank_le_card_height _).trans (by simp)
  · have hle := blockRestriction_rank_mono A hs
    rw [blockRestriction_good_subset A _ i j k hi hj hg (fun _ hx=>hx)] at hle
    have hd : ({i,j,k}:Finset (Fin 9)).card=3 := by
      simp [Finset.card_insert_of_notMem, ne_of_lt hi,ne_of_lt hj,ne_of_lt (hi.trans hj)]
    omega

theorem blockRestriction_bad_upper (A : Fin 9→Matrix (Fin 6) (Fin 2) K) (i j k : Fin 9) (_hi : i<j) (_hj : j<k) (h : (blockTriple A i j k).rank ≤ 4) :
    (blockRestriction A {i,j,k}).rank ≤ 4 := by
  have he : (blockTriple A i j k).submatrix id (fun ib : (↑({i,j,k}:Finset (Fin 9))) × Fin 2 => tripleEncode i j k ib.1.val ib.2) = blockRestriction A {i,j,k} := by
    ext a ib
    have hp := tripleEncode_spec i j k ib.1.val ib.1.property ib.2
    simp only [Matrix.submatrix_apply,id_eq,blockTriple,blockRestriction,hp.1,hp.2]
  rw [←he]
  exact (Matrix.rank_submatrix_le _ _ _).trans h


theorem block_rank_from_triples (A : Fin 9→Matrix (Fin 6) (Fin 2) K)
    (hg : ∀ i j k : Fin 9, i<j → j<k → ¬npBad {i,j,k} → (blockTriple A i j k).rank=6)
    (hb : ∀ i j k : Fin 9, i<j → j<k → npBad {i,j,k} → (blockTriple A i j k).rank≤4)
    (S : Finset (Fin 9)) : (blockRestriction A S).rank = 2*npRank S := by
  by_cases hbad : npBad S
  · obtain ⟨hd,i,j,k,hi,hj,he⟩:=np_bad_cover S hbad
    rw [npRank,ite_eq_left hbad,he]
    have hu := blockRestriction_bad_upper A i j k hi hj (hb i j k hi hj (he ▸ hbad))
    apply le_antisymm hu
    have hp : ({i,j}:Finset (Fin 9)).card=2 := by simp [Finset.card_insert_of_notMem,ne_of_lt hi]
    obtain ⟨a,b,c,ha,hb',hc,hsub⟩:=np_small_cover {i,j} (by omega)
    have hpRank:=blockRestriction_good_subset A {i,j} a b c ha hb' (hg a b c ha hb' hc) hsub
    have hm : ({i,j}:Finset (Fin 9)) ⊆ {i,j,k} := by simp
    have hl:=blockRestriction_rank_mono A hm
    rw [hpRank,hp] at hl
    omega
  · rw [npRank,ite_eq_right hbad]
    by_cases hsmall : S.card ≤ 2
    · obtain ⟨i,j,k,hi,hj,hg',hs⟩:=np_small_cover S hsmall
      rw [blockRestriction_good_subset A S i j k hi hj (hg i j k hi hj hg') hs]
      omega
    · obtain ⟨i,j,k,hi,hj,hg',hs⟩:=np_large_cover S (by omega) hbad
      rw [blockRestriction_contains_good A S i j k hi hj (hg i j k hi hj hg') hs]
      omega

#print axioms block_rank_from_triples
end
end PureMulti
