module
public import CertRow0
public import CertRow1
public import CertRow2
public import CertRow3
public import CertRow4
public import CertRow5
public import CertRow6
public import CertRow7
public import CertRow8
public import CertRow9
public import CertRow10
public import CertRow11
public import CertRow12
public import CertRow13
public import CertRow14
public import CertRow15
public import CertRow16
public import SignParity

@[expose] public section
namespace Wagner
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Finset
open scoped BigOperators

def allTriples : List SignTriple := rowData0 ++ rowData1 ++ rowData2 ++ rowData3 ++ rowData4 ++ rowData5 ++ rowData6 ++ rowData7 ++ rowData8 ++ rowData9 ++ rowData10 ++ rowData11 ++ rowData12 ++ rowData13 ++ rowData14 ++ rowData15 ++ rowData16

def halfData : List SignTriple := [(0,3190,3354),(0,3354,3502),(2,3354,3502),(18,3190,3354),(64,3266,3789),(0,3266,3502),(2,3266,3502),(66,3190,3266),(130,3266,3502),(66,3190,3266),(68,3190,3789),(192,3266,3789),(0,3190,3861),(20,3190,3861),(272,3354,3861),(288,3502,4001),(256,3354,4001),(256,3354,4001),(260,3502,3861),(288,3502,4001),(272,3354,3861),(0,3266,3861),(8,3354,3789),(64,3266,3789),(2,3266,3354),(32,3190,4001),(20,3190,3861),(32,3190,4001),(0,3266,3861),(128,3266,4001),(128,3266,4001),(128,3266,4001),(128,3266,4001),(0,3266,3861),(8,3354,3789),(256,3354,4001),(256,3354,4001),(66,3190,3266),(68,3190,3789),(272,3354,3861),(260,3502,3861),(272,3354,3861),(192,3266,3789),(18,3190,3354),(66,3190,3266),(2,3266,3354),(2,3266,3354),(2,3266,3354),(130,3266,3502),(2,3266,3354)]
def endpointHalf : List CyclePair := [(0,3190),(0,3266),(0,3266),(0,3354),(0,3502),(0,3861),(0,3861),(2,3266),(2,3266),(2,3266),(2,3354),(2,3354),(2,3354),(2,3502),(8,3354),(8,3789),(18,3190),(18,3354),(20,3190),(20,3861),(32,3190),(32,4001),(64,3266),(64,3789),(66,3190),(66,3190),(66,3266),(66,3266),(68,3190),(68,3789),(128,3266),(128,3266),(128,4001),(128,4001),(130,3266),(130,3502),(192,3266),(192,3789),(256,3354),(256,3354),(256,4001),(256,4001),(260,3502),(260,3861),(272,3354),(272,3354),(272,3861),(272,3861),(288,3502),(288,4001)]

theorem allTriples_decomp : allTriples.Perm (halfData++halfData.map tripleFlip) := by decide +kernel
theorem endpoints_decomp : (endpoints halfData).Perm (endpointHalf.flatMap fun x=>[x,x]) := by decide +kernel

theorem row_equation (c:Finset (Fin 12)→Finset (Fin 12)→ℤ)(o d:ℕ)
    (hpol:rayleigh witnessCycle we wf=sosPoly witnessCycle we wf c)
    (ho:o<1024)(hd:d<1024)(hOD:Disjoint (maskSet o) (maskSet d)) :
    leftMask o d=((rowTriples o d).map (tripleEval c)).sum := by
  have hu := Finset.union_subset (mask_avoid o ho) (mask_avoid d hd)
  have h := congrArg (fun (p : MvPolynomial (Fin 12) ℤ)=>p.coeff (expOD (maskSet o) (maskSet d))) hpol
  change (rayleigh witnessCycle we wf).coeff _ = (sosPoly witnessCycle we wf c).coeff _ at h
  rw [coeffL_eq _ _ _ _ _ hOD hu,coeffR_eq _ _ _ _ _ _ hOD hu,coeffL_fast,coeffR_fast _ _ _ ho hd hOD] at h
  exact h

theorem aggregate_equation (c:Finset (Fin 12)→Finset (Fin 12)→ℤ)
    (hpol:rayleigh witnessCycle we wf=sosPoly witnessCycle we wf c) :
    ((allTriples.map (tripleEval c)).sum)=8 := by
  simp only [allTriples,List.map_append,List.sum_append]
  have h0: ((rowData0.map (tripleEval c)).sum)=2 := by
    have h := row_equation c 12 370 hpol (by decide) (by decide) (by decide)
    rw [left0,right0] at h
    exact h.symm
  have h1: ((rowData1.map (tripleEval c)).sum)=2 := by
    have h := row_equation c 20 426 hpol (by decide) (by decide) (by decide)
    rw [left1,right1] at h
    exact h.symm
  have h2: ((rowData2.map (tripleEval c)).sum)=2 := by
    have h := row_equation c 22 424 hpol (by decide) (by decide) (by decide)
    rw [left2,right2] at h
    exact h.symm
  have h3: ((rowData3.map (tripleEval c)).sum)=2 := by
    have h := row_equation c 30 352 hpol (by decide) (by decide) (by decide)
    rw [left3,right3] at h
    exact h.symm
  have h4: ((rowData4.map (tripleEval c)).sum)=2 := by
    have h := row_equation c 67 652 hpol (by decide) (by decide) (by decide)
    rw [left4,right4] at h
    exact h.symm
  have h5: ((rowData5.map (tripleEval c)).sum)=2 := by
    have h := row_equation c 68 426 hpol (by decide) (by decide) (by decide)
    rw [left5,right5] at h
    exact h.symm
  have h6: ((rowData6.map (tripleEval c)).sum)=2 := by
    have h := row_equation c 70 424 hpol (by decide) (by decide) (by decide)
    rw [left6,right6] at h
    exact h.symm
  have h7: ((rowData7.map (tripleEval c)).sum)=2 := by
    have h := row_equation c 198 48 hpol (by decide) (by decide) (by decide)
    rw [left7,right7] at h
    exact h.symm
  have h8: ((rowData8.map (tripleEval c)).sum)=2 := by
    have h := row_equation c 198 296 hpol (by decide) (by decide) (by decide)
    rw [left8,right8] at h
    exact h.symm
  have h9: ((rowData9.map (tripleEval c)).sum)=6 := by
    have h := row_equation c 255 512 hpol (by decide) (by decide) (by decide)
    rw [left9,right9] at h
    exact h.symm
  have h10: ((rowData10.map (tripleEval c)).sum)=-2 := by
    have h := row_equation c 291 596 hpol (by decide) (by decide) (by decide)
    rw [left10,right10] at h
    exact h.symm
  have h11: ((rowData11.map (tripleEval c)).sum)=-2 := by
    have h := row_equation c 311 576 hpol (by decide) (by decide) (by decide)
    rw [left11,right11] at h
    exact h.symm
  have h12: ((rowData12.map (tripleEval c)).sum)=-2 := by
    have h := row_equation c 795 4 hpol (by decide) (by decide) (by decide)
    rw [left12,right12] at h
    exact h.symm
  have h13: ((rowData13.map (tripleEval c)).sum)=-2 := by
    have h := row_equation c 807 136 hpol (by decide) (by decide) (by decide)
    rw [left13,right13] at h
    exact h.symm
  have h14: ((rowData14.map (tripleEval c)).sum)=-6 := by
    have h := row_equation c 831 128 hpol (by decide) (by decide) (by decide)
    rw [left14,right14] at h
    exact h.symm
  have h15: ((rowData15.map (tripleEval c)).sum)=0 := by
    have h := row_equation c 859 132 hpol (by decide) (by decide) (by decide)
    rw [left15,right15] at h
    exact h.symm
  have h16: ((rowData16.map (tripleEval c)).sum)=-2 := by
    have h := row_equation c 1023 0 hpol (by decide) (by decide) (by decide)
    rw [left16,right16] at h
    exact h.symm
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
  decide

theorem mobius_no_signs (c:Finset (Fin 12)→Finset (Fin 12)→ℤ)
    (hc:∀S C,c S C=1∨c S C= -1) :
    rayleigh witnessCycle we wf ≠ sosPoly witnessCycle we wf c := by
  intro h
  have he := aggregate_equation c h
  have hm := parity_aggregate c hc allTriples halfData endpointHalf allTriples_decomp endpoints_decomp
  rw [he] at hm
  have hh : (8:ZMod 8)≠2*(halfData.length:ZMod 8) := by decide
  exact hh hm

#print axioms mobius_no_signs
end Wagner
