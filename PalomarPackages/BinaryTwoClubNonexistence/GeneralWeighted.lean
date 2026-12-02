module
public import GeneralGrid
public import RayleighPrincipal

@[expose] public section
namespace BinaryTwoClub
open Matrix
open scoped BigOperators

variable {K J:Type*} [Field K] [Fintype J] [DecidableEq J]

def pairExpression (a:Fin 3→Fin 5→K) (w:Fin 3→K):K :=
  (a 0 0-a 1 0)*(a 1 1-a 0 1)*w 0*w 1+
  (a 0 0-a 2 0)*(a 2 1-a 0 1)*w 0*w 2+
  (a 1 0-a 2 0)*(a 2 1-a 1 1)*w 1*w 2

omit [Fintype J] [DecidableEq J] in
theorem pairExpression_support (a:Fin 3→Fin 5→K)
    (ha:∀i,Function.Injective (fun r=>a r i)) (i j k:Fin 3) (w:Fin 3→K)
    (hw:∀r,w r≠0↔i≠r∧j≠r∧k≠r):
    pairExpression a w≠0↔i=j∧j=k := by
  have hw0 (r:Fin 3): w r=0↔i=r∨j=r∨k=r := by
    constructor
    · intro hz
      by_contra hn
      push Not at hn
      exact (hw r).mpr hn hz
    · intro hh
      by_contra hz
      have hn := (hw r).mp hz
      tauto
  have hn (r s:Fin 3) (c:Fin 5) (h:r≠s):a r c-a s c≠0 :=
    sub_ne_zero.mpr fun hz=>h (ha c hz)
  unfold pairExpression
  constructor
  · intro hnon
    by_contra hn'
    have hz (r s:Fin 3) (hrs:r≠s):w r*w s=0 := by
      by_contra hne
      have hr: i≠r∧j≠r∧k≠r := (hw r).mp (mul_ne_zero_iff.mp hne).1
      have hs: i≠s∧j≠s∧k≠s := (hw s).mp (mul_ne_zero_iff.mp hne).2
      have remaining (u v:Fin 3) (hu:u≠r∧u≠s) (hv:v≠r∧v≠s):u=v := by
        apply Fin.eq_of_val_eq
        have hrv : r.val≠s.val := fun h=>hrs (Fin.eq_of_val_eq h)
        have hur : u.val≠r.val := fun h=>hu.1 (Fin.eq_of_val_eq h)
        have hus : u.val≠s.val := fun h=>hu.2 (Fin.eq_of_val_eq h)
        have hvr : v.val≠r.val := fun h=>hv.1 (Fin.eq_of_val_eq h)
        have hvs : v.val≠s.val := fun h=>hv.2 (Fin.eq_of_val_eq h)
        omega
      exact hn' ⟨remaining i j ⟨hr.1,hs.1⟩ ⟨hr.2.1,hs.2.1⟩,
        remaining j k ⟨hr.2.1,hs.2.1⟩ ⟨hr.2.2,hs.2.2⟩⟩
    have h01:=hz 0 1 (by decide)
    have h02:=hz 0 2 (by decide)
    have h12:=hz 1 2 (by decide)
    exact hnon (by
      rw [mul_assoc _ (w 0) (w 1),mul_assoc _ (w 0) (w 2),mul_assoc _ (w 1) (w 2),h01,h02,h12]
      simp)
  · rintro ⟨hij,hjk⟩
    subst j; subst k
    fin_cases i
    · have h0:= (hw0 0).mpr (by decide)
      have h1:= (hw 1).mpr (by decide)
      have h2:= (hw 2).mpr (by decide)
      simpa [h0] using mul_ne_zero (mul_ne_zero (mul_ne_zero (hn 1 2 0 (by decide)) (hn 2 1 1 (by decide))) h1) h2
    · have h1:= (hw0 1).mpr (by decide)
      have h0:= (hw 0).mpr (by decide)
      have h2:= (hw 2).mpr (by decide)
      simpa [h1] using mul_ne_zero (mul_ne_zero (mul_ne_zero (hn 0 2 0 (by decide)) (hn 2 0 1 (by decide))) h0) h2
    · have h2:= (hw0 2).mpr (by decide)
      have h0:= (hw 0).mpr (by decide)
      have h1:= (hw 1).mpr (by decide)
      simpa [h2] using mul_ne_zero (mul_ne_zero (mul_ne_zero (hn 0 1 0 (by decide)) (hn 1 0 1 (by decide))) h0) h1

variable [CharP K 2]

theorem weighted_block_impossible
    (A:Matrix (Fin 2) (Fin 2) K) (B:Matrix (Fin 2) (Fin 3⊕J) K)
    (C:Matrix (Fin 3⊕J) (Fin 2) K) (D:Matrix (Fin 3⊕J) (Fin 3⊕J) K)
    (a:Fin 3→Fin 5→K) (w:Fin 3→K)
    (ha:∀i,Function.Injective (fun r=>a r i)) (hw:∀r,w r≠0)
    (h:∀x y z u v:K,blockVal A B C (addFree D ![z,u,v]) x y =
       ∑ r:Fin 3,w r*(x+a r 0)*(y+a r 1)*tailWeight a z u v r):False := by
  have hp :∀i j k,generalGridCross A B C D a 0 1 i j k *
      generalGridCross A B C D a 1 0 i j k≠0↔i=j∧j=k := by
    intro i j k
    let z:=a i 2
    let u:=a j 3
    let v:=a k 4
    change crossVal A B C (addFree D ![z,u,v]) 0 1*
      crossVal A B C (addFree D ![z,u,v]) 1 0≠0↔_
    rw [←rayleigh_general]
    have he : blockDelta A B C (addFree D ![z,u,v]) =
        pairExpression a (fun r=>w r*tailWeight a z u v r) := by
      simp only [blockDelta,h,pairExpression,Fin.sum_univ_three]
      ring
    rw [he]
    apply pairExpression_support a ha i j k
    intro r
    rw [mul_ne_zero_iff,grid_weight ha]
    simp [hw]
  exact grid_impossible _ _ _ _ (fun i=>(interp_nonzero a ha i).1)
    (fun i=>(interp_nonzero a ha i).2) (generalGridCross_affine A B C D a 0 1 ha)
    (generalGridCross_affine A B C D a 1 0 ha) hp

#print axioms weighted_block_impossible
end BinaryTwoClub
