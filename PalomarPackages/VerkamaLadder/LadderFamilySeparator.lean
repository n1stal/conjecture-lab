module

public import LadderFamilyRun

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace VerkamaSharp
noncomputable section
open D5.S3.Combinatorics.Permutation.Verkama62Local

theorem edge_symm {k N : ℕ} (hk : 1 ≤ k) (hN : 2 ≤ N)
    (a b : Role N) : roleEdge hk hN a b ↔ roleEdge hk hN b a := by
  unfold roleEdge posAdj
  tauto

theorem no_adjacent_up {k N : ℕ} (hk : 1 ≤ k) {i j : ℕ}
    (hij : i+1=j) (hi : UpSwap k N i) : ¬UpSwap k N j := by
  intro hj
  have hmi := hi.1
  have hmj := up_mod hj
  rw [hij] at hmi
  omega

theorem separator_neighbors {k N : ℕ} (hk : 1 ≤ k) (hN : 2 ≤ N)
    (i : Fin N) (hi : 2 ≤ i.val) (hd : DownSwap k i.val) :
    let j : Fin N := ⟨i.val-1, by have := i.isLt; omega⟩
    let A := posEquiv hN (i,false)
    let B := posEquiv hN (i,true)
    let S := rungPrefix hN i.val
    neighbours (familyPerm hk hN) S A =
      {posEquiv hN (j,false), posEquiv hN (j,true)} ∧
    neighbours (familyPerm hk hN) (insert A S) B =
      {posEquiv hN (j,false), A} := by
  dsimp only
  let j : Fin N := ⟨i.val-1, by have := i.isLt; omega⟩
  have hj : j.val+1=i.val := by dsimp [j]; omega
  have hu : UpSwap k N j.val := by
    unfold UpSwap
    rw [hj]
    exact ⟨hd.1,i.isLt⟩
  have hsi := swap_val_down hk i hd
  have hsj := swap_val_up j hu
  change neighbours (familyPerm hk hN) (rungPrefix hN i.val) (posEquiv hN (i,false)) =
      {posEquiv hN (j,false),posEquiv hN (j,true)} ∧
    neighbours (familyPerm hk hN) (insert (posEquiv hN (i,false)) (rungPrefix hN i.val))
      (posEquiv hN (i,true)) = {posEquiv hN (j,false),posEquiv hN (i,false)}
  constructor
  · ext p
    obtain ⟨⟨a,b⟩,rfl⟩ := (posEquiv hN).surjective p
    have hmem : posEquiv hN (a,b) ∈
        neighbours (familyPerm hk hN) (rungPrefix hN i.val) (posEquiv hN (i,false)) ↔
        a.val < i.val ∧ roleEdge hk hN (a,b) (i,false) := by
      simp [neighbours,prefix_mem,roleEdge,posAdj]
    rw [hmem]
    simp only [Finset.mem_insert,Finset.mem_singleton,(posEquiv hN).apply_eq_iff_eq]
    cases b
    · simp only [Prod.mk.injEq,and_true,Bool.false_eq_true,and_false,or_false,AA_edge]
      constructor
      · rintro ⟨ha,h⟩
        have hh : (indexSwap k N i).val < (indexSwap k N a).val := by omega
        have := (swap_inv_iff hk a i ha).mp hh
        exact Fin.ext (by omega)
      · intro h
        subst a
        exact ⟨by omega,Or.inl ⟨by omega,by omega⟩⟩
    · rw [edge_symm hk hN,cross_edge]
      simp only [Prod.mk.injEq,and_true,Bool.true_eq_false,and_false,false_or]
      constructor
      · intro h
        exact Fin.ext (by omega)
      · intro h; subst a; omega
  · ext p
    obtain ⟨⟨a,b⟩,rfl⟩ := (posEquiv hN).surjective p
    have hmem : posEquiv hN (a,b) ∈
        neighbours (familyPerm hk hN) (insert (posEquiv hN (i,false)) (rungPrefix hN i.val))
        (posEquiv hN (i,true)) ↔
        ((a,b) = (i,false) ∨ a.val < i.val) ∧ roleEdge hk hN (a,b) (i,true) := by
      simp [neighbours,prefix_mem,roleEdge,posAdj]
    rw [hmem]
    simp only [Finset.mem_insert,Finset.mem_singleton,(posEquiv hN).apply_eq_iff_eq]
    cases b
    · simp only [Prod.mk.injEq,and_true,cross_edge]
      constructor
      · rintro ⟨ha,hx,hy⟩
        rcases ha with h|h
        · exact Or.inr h
        · left
          apply Fin.ext
          have hc := swap_val_close (k:=k) a
          by_contra hn
          have ha' : a.val+1=j.val := by omega
          have hs : (indexSwap k N a).val=a.val+1 := by omega
          exact no_adjacent_up hk ha' ((swap_up_iff hk a).mp hs) hu
      · rintro (h|h)
        · subst a; omega
        · subst a; omega
    · simp [BB_edge]

end
end VerkamaSharp
