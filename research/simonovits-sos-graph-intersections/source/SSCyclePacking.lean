module
public import SSCyclePackingGroup
public import SSGraphAssemble

@[expose] public section
namespace SSGraphIntersections
namespace UnionCounterexample
open Finset
open scoped Classical

/-- Arbitrary finite host families with all pair intersections in one
fixed color class of the even-cycle targets have a polynomial bound.
The rows themselves can be arbitrary simple graphs. -/
theorem cycle_allowed_upper {n:ℕ}
    (A:∀q,Fin (cycleN q)→Finset (Fin (cycleSlots q)))
    (hA:∀q,FourSeparated (A q))
    (col:∀q,Edge (cycleN q)→Bool) (b:Bool)
    (hRamsey:∀ q (C:Finset (Fin (cycleN q))),
      (∀x∈C,∀y∈C,x≠y→col q (edge x y)=b)→C.card≤cycleSlots q)
    (F:Finset (Graph n)) (hF:FamilyOK (CycleAllowed A col b) F) :
    F.card≤8*(n+1)^6 := by
  classical
  let R:=F\highRows F 2
  have hhi : (highRows F 2).card≤n^4 := by
    apply highRows_bound
    intro G hG H hH hn v
    obtain ⟨q,i,j,_,_,hshape⟩:=hF.2 G hG H hH hn
    exact hshape.2.1 v
  have hRsub:R⊆F := Finset.sdiff_subset
  have hD : ∀ G∈R,DegTwo G := fun G hG=>graph_remaining_deg hG
  have hC : ∀ G∈R,∀ H∈R,G≠H→CycleCovered (G∩H) := by
    intro G hG H hH hn
    obtain ⟨q,i,j,_,_,hshape⟩:=hF.2 G (hRsub hG) H (hRsub hH) hn
    exact hshape.2.2.1
  have hW : ∀ G∈R,∀ H∈R,G≠H→∀ l,(cycleAtomsAt (G∩H) l).card≤2 := by
    intro G hG H hH hn l
    obtain ⟨q,i,j,_,_,hshape⟩:=hF.2 G (hRsub hG) H (hRsub hH) hn
    exact cycleShape_width hshape l
  have hheavy := cycle_heavy_bound hD hC hW
  let L := R\cycleHeavy R
  have hLsub:L⊆R := Finset.sdiff_subset
  have hlight : ∀ G∈L,∀ l,(cycleAtomsAt G l).card≤2 :=
    fun G hG=>cycle_light_width hG
  have hL : L.card≤1+n*(n*n+4) := by
    by_cases hsmall:L.card≤1
    · omega
    have hlarge:1<L.card := by omega
    obtain ⟨G0,hG0⟩:=card_pos.mp (by omega:0<L.card)
    let U:=cycleAtoms G0
    let group (C:Graph n):=L.filter fun G=>C∈cycleAtoms G
    have hgroup (C:Graph n) (hCU:C∈U) :
        (group C).card≤n*n+4 := by
      by_cases hsmall' : (group C).card≤1
      · omega
      have hlarge' : 1<(group C).card := by omega
      have h0group:G0∈group C := mem_filter.mpr ⟨hG0,hCU⟩
      obtain ⟨H0,hH0,hne⟩:=Finset.exists_mem_ne hlarge' G0
      have hH0L := (mem_filter.mp hH0).1
      have hH0C := (mem_filter.mp hH0).2
      obtain ⟨q,i,j,hnij,hcol,hshape⟩:=
        hF.2 G0 (hRsub (hLsub hG0)) H0 (hRsub (hLsub hH0L)) hne.symm
      have hshared : C∈cycleAtoms (G0∩H0) := by
        rw [cycleAtoms_inter]
        exact mem_inter.mpr ⟨hCU,hH0C⟩
      have hq (G:Graph n) (hG:G∈group C) (H:Graph n) (hH:H∈group C)
          (hn:G≠H) : ∃ x y:Fin (cycleN q),x≠y ∧ col q (edge x y)=b ∧
          CycleShape (cycleLen q) (label (A q) x y) (G∩H) := by
        have hGL := (mem_filter.mp hG).1
        have hHL := (mem_filter.mp hH).1
        have hshared' : C∈cycleAtoms (G∩H) := by
          rw [cycleAtoms_inter]
          exact mem_inter.mpr ⟨(mem_filter.mp hG).2,(mem_filter.mp hH).2⟩
        exact cycleAllowed_same_scale hshape hshared
          (hF.2 G (hRsub (hLsub hGL)) H (hRsub (hLsub hHL)) hn) hshared'
      exact cycle_fixed_group_bound (A q) (hA q) (col q) b (hRamsey q)
        (group C) (fun G hG=>hlight G (mem_filter.mp hG).1) hq
    have hcover : L.erase G0⊆U.biUnion group := by
      intro G hG
      have hGL := (mem_erase.mp hG).2
      have hn := (mem_erase.mp hG).1
      have hh := hF.2 G0 (hRsub (hLsub hG0)) G (hRsub (hLsub hGL)) hn.symm
      obtain ⟨C,hC'⟩:=cycleAllowed_nonempty hh
      rw [cycleAtoms_inter] at hC'
      exact mem_biUnion.mpr ⟨C,(mem_inter.mp hC').1,
        mem_filter.mpr ⟨hGL,(mem_inter.mp hC').2⟩⟩
    have hcov:=Finset.card_le_card hcover
    have hsum := card_biUnion_le_card_mul U group (n*n+4) hgroup
    have hU : U.card≤n := cycleAtoms_card (hD _ (hLsub hG0))
    have hmul := Nat.mul_le_mul_right (n*n+4) hU
    rw [Finset.card_erase_of_mem hG0] at hcov
    omega
  have hsplit := graph_split_card (D:=2) F
  change R.card+(highRows F 2).card=F.card at hsplit
  have hsplit' := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun G=>∃ k:ℕ,3≤(cycleAtomsAt G k).card) R)
  change L.card+(cycleHeavy R).card=R.card at hsplit'
  have hn1 : 1≤(n+1)^6 := Nat.one_le_pow _ _ (by omega)
  have hn4:n^4≤(n+1)^6 :=
    (Nat.pow_le_pow_left (show n≤n+1 by omega) 4).trans
    (Nat.pow_le_pow_right (show 0<n+1 by omega) (by decide))
  have hn6:(n*n)^3≤(n+1)^6 := by
    rw [show (n*n)^3=n^6 by ring]
    exact Nat.pow_le_pow_left (by omega) _
  have hn3 : n*(n*n+4)≤5*(n+1)^6 := by
    have hbase:n*n+4≤5*(n+1)^2 := by nlinarith
    calc
      _≤(n+1)*(5*(n+1)^2) := Nat.mul_le_mul (by omega) hbase
      _=5*(n+1)^3 := by ring
      _≤5*(n+1)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  omega

end UnionCounterexample
end SSGraphIntersections
#print axioms SSGraphIntersections.UnionCounterexample.cycle_allowed_upper
