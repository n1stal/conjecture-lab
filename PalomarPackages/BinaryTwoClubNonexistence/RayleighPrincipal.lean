module
public import RayleighCofactorGrid
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace BinaryTwoClub
open Matrix Finset
open scoped BigOperators
variable {K:Type*} [Field K]

def tailWeight (a:Fin 3→Fin 5→K) (z u v:K) (r:Fin 3):K :=
  (z+a r 2)*(u+a r 3)*(v+a r 4)

theorem det_coeffs (A:Matrix (Fin 5) (Fin 5) K) (a:Fin 3→Fin 5→K)
    (h:∀S:Finset (Fin 5),principal A S=∑r:Fin 3,∏ i∈S,a r i)
    (z u v:K):
    (tailMatrix A z u v).det=∑r:Fin 3,a r 0*a r 1*tailWeight a z u v r ∧
    minor5 (tailMatrix A z u v) 0 0=∑r:Fin 3,a r 1*tailWeight a z u v r ∧
    minor5 (tailMatrix A z u v) 1 1=∑r:Fin 3,a r 0*tailWeight a z u v r ∧
    minorTail5 (tailMatrix A z u v)=∑r:Fin 3,tailWeight a z u v r := by
  let B:=tailMatrix A z u v
  let c0:=∑r:Fin 3,a r 0*a r 1*tailWeight a z u v r
  let c1:=∑r:Fin 3,a r 1*tailWeight a z u v r
  let c2:=∑r:Fin 3,a r 0*tailWeight a z u v r
  let c3:=∑r:Fin 3,tailWeight a z u v r
  have he (x y:K):
      B.det+x*minor5 B 0 0+y*minor5 B 1 1+x*y*minorTail5 B=
        c0+x*c1+y*c2+x*y*c3 := by
    change ((tailMatrix A z u v).det + _ + _ + _) = _
    rw [←full_det_bilinear,product_sum_det a h]
    simp [val5,Fin.prod_univ_succ,Fin.sum_univ_succ,tailWeight,c0,c1,c2,c3]
    ring
  have h0:B.det=c0 := by simpa using he 0 0
  have h1:minor5 B 0 0=c1 := by
    have hx:=he 1 0
    simp at hx
    exact add_left_cancel (h0 ▸ hx)
  have h2:minor5 B 1 1=c2 := by
    have hy:=he 0 1
    simp at hy
    exact add_left_cancel (h0 ▸ hy)
  have h3:minorTail5 B=c3 := by
    have hxy:=he 1 1
    simp [h0,h1,h2] at hxy
    exact hxy
  exact ⟨h0,h1,h2,h3⟩

def rayleighWeights (a:Fin 3→Fin 5→K) (z u v:K):K :=
  let w:=tailWeight a z u v
  (a 0 0-a 1 0)*(a 1 1-a 0 1)*w 0*w 1+
  (a 0 0-a 2 0)*(a 2 1-a 0 1)*w 0*w 2+
  (a 1 0-a 2 0)*(a 2 1-a 1 1)*w 1*w 2

theorem rayleigh_eval (A:Matrix (Fin 5) (Fin 5) K) (a:Fin 3→Fin 5→K)
    (h:∀S:Finset (Fin 5),principal A S=∑r:Fin 3,∏ i∈S,a r i)
    (z u v:K):
    minor5 (tailMatrix A z u v) 0 1 * minor5 (tailMatrix A z u v) 1 0 =
      rayleighWeights a z u v := by
  obtain ⟨h0,h1,h2,h3⟩:=det_coeffs A a h z u v
  rw [←desnanot5,h0,h1,h2,h3]
  simp [rayleighWeights,Fin.sum_univ_succ]
  ring

variable [CharP K 2]

theorem grid_weight {a:Fin 3→Fin 5→K}(ha:∀ i,Function.Injective (fun r=>a r i))
    (i j k r:Fin 3):
    tailWeight a (a i 2) (a j 3) (a k 4) r≠0↔i≠r∧j≠r∧k≠r := by
  have hne (s t:Fin 3) (c:Fin 5):a s c+a t c≠0↔s≠t := by
    simp only [ne_eq,CharTwo.add_eq_zero]
    exact not_congr (ha c).eq_iff
  simp [tailWeight,hne,and_assoc]

theorem grid_rayleigh_support (a:Fin 3→Fin 5→K)
    (ha:∀i,Function.Injective (fun r=>a r i)) (i j k:Fin 3):
    rayleighWeights a (a i 2) (a j 3) (a k 4)≠0↔i=j∧j=k := by
  let w:=tailWeight a (a i 2) (a j 3) (a k 4)
  have hw (r:Fin 3):w r≠0↔i≠r∧j≠r∧k≠r := grid_weight ha i j k r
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
  change ((a 0 0-a 1 0)*(a 1 1-a 0 1)*w 0*w 1+
    (a 0 0-a 2 0)*(a 2 1-a 0 1)*w 0*w 2+
    (a 1 0-a 2 0)*(a 2 1-a 1 1)*w 1*w 2)≠0↔_
  constructor
  · intro hnon
    by_contra hn'
    have hz (r s:Fin 3) (hrs:r≠s):w r*w s=0 := by
      by_contra hne
      have hr: i≠r∧j≠r∧k≠r := (hw r).mp (mul_ne_zero_iff.mp hne).1
      have hs: i≠s∧j≠s∧k≠s := (hw s).mp (mul_ne_zero_iff.mp hne).2
      have remaining (u v:Fin 3)(hu:u≠r∧u≠s)(hv:v≠r∧v≠s):u=v := by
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

theorem principal_sum_impossible (A:Matrix (Fin 5) (Fin 5) K) (a:Fin 3→Fin 5→K)
    (ha:∀i,Function.Injective (fun r=>a r i))
    (h:∀S:Finset (Fin 5),principal A S=∑r:Fin 3,∏ i∈S,a r i):False := by
  have hp :∀i j k,gridCross A a true i j k*gridCross A a false i j k≠0↔i=j∧j=k := by
    intro i j k
    change minor5 (tailMatrix A (a i 2) (a j 3) (a k 4)) 0 1*
      minor5 (tailMatrix A (a i 2) (a j 3) (a k 4)) 1 0≠0↔_
    rw [rayleigh_eval A a h]
    exact grid_rayleigh_support a ha i j k
  exact grid_impossible _ _ _ _ (fun i=>(interp_nonzero a ha i).1)
    (fun i=>(interp_nonzero a ha i).2) (gridCross_affine A a true ha)
    (gridCross_affine A a false ha) hp

#print axioms principal_sum_impossible

end BinaryTwoClub
