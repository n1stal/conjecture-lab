module
public import GeneralPairFast
public import LinearCertData
public import WagnerCycleConnectQuick
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace Wagner
open Finset MvPolynomial
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
variable {R:Type*}[CommRing R][CharZero R]

omit [CharZero R] in
theorem general_row_eq (g:Finset (Fin 12)→Finset (Fin 12)→Finset (Fin 12)→R)(o d:ℕ)
    (hpol:map (Int.castRingHom R) (rayleigh witnessCycle we wf)=cyclePairPoly witnessCycle we wf g)
    (ho:o<1024)(hd:d<1024)(hOD:Disjoint (maskSet o) (maskSet d)) :
    (leftMask o d:R)=((rowTriples o d).map (generalTripleEval g)).sum := by
  have hu:=Finset.union_subset (mask_avoid o ho) (mask_avoid d hd)
  have h := congrArg (fun (p:MvPolynomial (Fin 12) R)=>p.coeff (expOD (maskSet o) (maskSet d))) hpol
  rw [coeff_map,coeffL_eq _ _ _ _ _ hOD hu,coeffL_fast,coeffCyclePair_fast _ _ _ ho hd hOD] at h
  exact h

theorem arbitrary_cycle_pairs_impossible (g:Finset (Fin 12)→Finset (Fin 12)→Finset (Fin 12)→R) :
    map (Int.castRingHom R) (rayleigh witnessCycle we wf) ≠ cyclePairPoly witnessCycle we wf g := by
  intro hpol
  have h0: ((rowData3.map (generalTripleEval g)).sum) = ((2:ℤ):R) := by
    have h:=general_row_eq g 30 352 hpol (by decide) (by decide) (by decide)
    rw [left3,right3] at h
    exact h.symm
  have h1: ((rowData4.map (generalTripleEval g)).sum) = ((2:ℤ):R) := by
    have h:=general_row_eq g 67 652 hpol (by decide) (by decide) (by decide)
    rw [left4,right4] at h
    exact h.symm
  have h2: ((linearData2.map (generalTripleEval g)).sum) = ((2:ℤ):R) := by
    have h:=general_row_eq g 74 400 hpol (by decide) (by decide) (by decide)
    rw [linearLeft2,linearRight2] at h
    exact h.symm
  have h3: ((rowData7.map (generalTripleEval g)).sum) = ((2:ℤ):R) := by
    have h:=general_row_eq g 198 48 hpol (by decide) (by decide) (by decide)
    rw [left7,right7] at h
    exact h.symm
  have h4: ((rowData8.map (generalTripleEval g)).sum) = ((2:ℤ):R) := by
    have h:=general_row_eq g 198 296 hpol (by decide) (by decide) (by decide)
    rw [left8,right8] at h
    exact h.symm
  have h5: ((rowData9.map (generalTripleEval g)).sum) = ((6:ℤ):R) := by
    have h:=general_row_eq g 255 512 hpol (by decide) (by decide) (by decide)
    rw [left9,right9] at h
    exact h.symm
  have h6: ((rowData11.map (generalTripleEval g)).sum) = ((-2:ℤ):R) := by
    have h:=general_row_eq g 311 576 hpol (by decide) (by decide) (by decide)
    rw [left11,right11] at h
    exact h.symm
  have h7: ((linearData7.map (generalTripleEval g)).sum) = ((-2:ℤ):R) := by
    have h:=general_row_eq g 323 660 hpol (by decide) (by decide) (by decide)
    rw [linearLeft7,linearRight7] at h
    exact h.symm
  have h8: ((linearData8.map (generalTripleEval g)).sum) = ((-6:ℤ):R) := by
    have h:=general_row_eq g 511 512 hpol (by decide) (by decide) (by decide)
    rw [linearLeft8,linearRight8] at h
    exact h.symm
  have h9: ((rowData12.map (generalTripleEval g)).sum) = ((-2:ℤ):R) := by
    have h:=general_row_eq g 795 4 hpol (by decide) (by decide) (by decide)
    rw [left12,right12] at h
    exact h.symm
  have h10: ((rowData13.map (generalTripleEval g)).sum) = ((-2:ℤ):R) := by
    have h:=general_row_eq g 807 136 hpol (by decide) (by decide) (by decide)
    rw [left13,right13] at h
    exact h.symm
  have h11: ((rowData14.map (generalTripleEval g)).sum) = ((-6:ℤ):R) := by
    have h:=general_row_eq g 831 128 hpol (by decide) (by decide) (by decide)
    rw [left14,right14] at h
    exact h.symm
  have h12: ((rowData15.map (generalTripleEval g)).sum) = ((0:ℤ):R) := by
    have h:=general_row_eq g 859 132 hpol (by decide) (by decide) (by decide)
    rw [left15,right15] at h
    exact h.symm
  have h13: ((rowData16.map (generalTripleEval g)).sum) = ((-2:ℤ):R) := by
    have h:=general_row_eq g 1023 0 hpol (by decide) (by decide) (by decide)
    rw [left16,right16] at h
    exact h.symm
  have hcancel: ((posLinearTriples.map (generalTripleEval g)).sum) =
      ((negLinearTriples.map (generalTripleEval g)).sum) := (linear_triplets_cancel.map (generalTripleEval g)).sum_eq
  simp only [posLinearTriples,negLinearTriples,List.map_append,List.sum_append] at hcancel
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13] at hcancel
  norm_num at hcancel

theorem rayleigh_cycle_congr (P Q:Finset (Fin 12)→Prop)[hP:DecidablePred P][hQ:DecidablePred Q]
    (h:P=Q) : @rayleigh (Fin 12) _ _ P hP we wf = @rayleigh (Fin 12) _ _ Q hQ we wf := by
  subst Q
  have he:hP=hQ:=Subsingleton.elim _ _
  cases he
  rfl

omit [CharZero R] in
theorem pairPoly_cycle_congr (P Q:Finset (Fin 12)→Prop)[hP:DecidablePred P][hQ:DecidablePred Q]
    (h:P=Q)(g:Finset (Fin 12)→Finset (Fin 12)→Finset (Fin 12)→R) :
    @cyclePairPoly (Fin 12) _ _ R _ P hP we wf g = @cyclePairPoly (Fin 12) _ _ R _ Q hQ we wf g := by
  subst Q
  have he:hP=hQ:=Subsingleton.elim _ _
  cases he
  rfl

/-- Strictly stronger than the prescribed sign-constrained SOS disproof:
even arbitrary cycle-pair coefficients over a characteristic-zero ring
cannot produce this forest Rayleigh difference. -/
theorem mobius_no_cycle_pair_representation
    (g:Finset (Fin 12)→Finset (Fin 12)→Finset (Fin 12)→R) :
    map (Int.castRingHom R)
      (pderiv we (fullForestPoly witnessActualCycle)*
        pderiv wf (fullForestPoly witnessActualCycle) -
        fullForestPoly witnessActualCycle *
          pderiv we (pderiv wf (fullForestPoly witnessActualCycle))) ≠
      cyclePairPoly witnessActualCycle we wf g := by
  intro h
  rw [←rayleigh_source witnessActualCycle (show we≠wf by decide)] at h
  have hcycle : witnessActualCycle=witnessCycle := by
    funext C
    exact propext (witness_cycles_exact C).symm
  rw [rayleigh_cycle_congr _ _ hcycle,pairPoly_cycle_congr _ _ hcycle g] at h
  exact arbitrary_cycle_pairs_impossible g h

#print axioms mobius_no_cycle_pair_representation
end Wagner
