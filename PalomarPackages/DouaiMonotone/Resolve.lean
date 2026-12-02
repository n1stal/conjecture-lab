module
public import Curvature
public import Mathlib.Data.Int.GCD
public import Mathlib.Algebra.Ring.Divisibility.Basic

@[expose] public section
namespace DouaiRankTwo

/-- Primitive integral ray, represented by extendability to a determinant-one basis. -/
def Primitive (u : Ray) : Prop := ∃ z : Ray, det u z=1

theorem primitive_iff_gcd (u : Ray) : Primitive u ↔ Int.gcd u.1 u.2=1 := by
  constructor
  · rintro ⟨z,hz⟩
    have h1 : (Int.gcd u.1 u.2 : ℤ) ∣ u.1 := Int.gcd_dvd_left _ _
    have h2 : (Int.gcd u.1 u.2 : ℤ) ∣ u.2 := Int.gcd_dvd_right _ _
    have hh := dvd_sub (dvd_mul_of_dvd_left h1 z.2) (dvd_mul_of_dvd_left h2 z.1)
    change (Int.gcd u.1 u.2 : ℤ) ∣ det u z at hh
    rw [hz] at hh
    obtain ⟨k,hk⟩ := hh
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hk.symm with he|he <;> omega
  · intro h
    refine ⟨(-Int.gcdB u.1 u.2,Int.gcdA u.1 u.2),?_⟩
    have he := Int.gcd_eq_gcd_ab u.1 u.2
    rw [h] at he
    unfold det
    push_cast at he
    linarith

def negRay (u : Ray) : Ray := (-u.1,-u.2)
def addRay (u v : Ray) : Ray := (u.1+v.1,u.2+v.2)
def scaleRay (k : ℤ) (u : Ray) : Ray := (k*u.1,k*u.2)

theorem det_antisymm (u v : Ray) : det u v = -det v u := by unfold det; ring
theorem det_add_right (u v w : Ray) : det u (addRay v w) = det u v+det u w := by
  unfold det addRay; ring
theorem det_add_left (u v w : Ray) : det (addRay u v) w = det u w+det v w := by
  unfold det addRay; ring
theorem det_scale_left (u v : Ray) (k : ℤ) : det (scaleRay k u) v=k*det u v := by
  unfold det scaleRay; ring
theorem det_scale_right (u v : Ray) (k : ℤ) : det u (scaleRay k v)=k*det u v := by
  unfold det scaleRay; ring
theorem det_self (u : Ray) : det u u=0 := by unfold det; ring

theorem primitive_left {u v : Ray} (hd : det u v=1) : Primitive u := ⟨v,hd⟩
theorem primitive_right {u v : Ray} (hd : det u v=1) : Primitive v := by
  refine ⟨negRay u,?_⟩
  unfold det negRay at *
  linarith [show v.1*(-u.2)-v.2*(-u.1)=u.1*v.2-u.2*v.1 by ring]

/-- A rank-two basis's determinant coordinates reconstruct any integral vector. -/
theorem basis_coordinates {u v : Ray} (hd : det u v=1) (w : Ray) :
    addRay (scaleRay (det w v) u) (scaleRay (det u w) v)=w := by
  apply Prod.ext
  · change det w v*u.1+det u w*v.1=w.1
    rw [show det w v*u.1+det u w*v.1=w.1*det u v by unfold det; ring,hd,mul_one]
  · change det w v*u.2+det u w*v.2=w.2
    rw [show det w v*u.2+det u w*v.2=w.2*det u v by unfold det; ring,hd,mul_one]

/-- For a genuine nonunimodular cone choose a primitive internal ray by
reducing the second determinant modulo the cone determinant. The first
determinant is one; both new cone determinants are strictly smaller. -/
theorem split_singular {u v : Ray} (hu : Primitive u) (hv : Primitive v)
    (hD : 1<det u v) :
    ∃ w : Ray, Primitive w ∧ det u w=1 ∧ 0<det w v ∧ det w v<det u v := by
  obtain ⟨x,hx⟩ := hu
  let D := det u v
  let b := det x v
  let k := -(b / D)
  let w := addRay x (scaleRay k u)
  have h1 : det u w=1 := by
    simp [w,det_add_right,det_scale_right,det_self,hx]
  have hmod : det w v = b % D := by
    rw [show det w v = b+k*D by simp [w,det_add_left,det_scale_left,b,D]]
    dsimp [k]
    have hl := Int.emod_add_mul_ediv b D
    nlinarith
  have hDp : 0<D := by dsimp [D]; omega
  have hr0 : 0≤det w v := by rw [hmod]; exact Int.emod_nonneg _ (ne_of_gt hDp)
  have hrD : det w v<D := by rw [hmod]; exact Int.emod_lt_of_pos _ hDp
  have hp : 0<det w v := by
    by_contra! hn
    have hz : det v w=0 := by rw [det_antisymm]; omega
    obtain ⟨z,hzv⟩ := hv
    have he := basis_coordinates hzv w
    rw [hz] at he
    have hw : scaleRay (det w z) v=w := by
      simpa [scaleRay,addRay] using he
    have hprod : det w z*D=1 := by rw [← det_scale_right,hw,h1]
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hprod with hh|hh <;> omega
  exact ⟨w,primitive_right h1,h1,hp,hrD⟩

/-- Smooth path from initial to final ray with no coordinate restrictions. -/
inductive SmoothPath : Ray → List Ray → Ray → Prop
  | nil (u v : Ray) : det u v=1 → SmoothPath u [] v
  | cons (u w v : Ray) (xs : List Ray) :
      det u w=1 → SmoothPath w xs v → SmoothPath u (w::xs) v

theorem det_plucker (u w z v : Ray) :
    det u z*det w v=det u w*det z v+det u v*det w z := by
  unfold det
  ring

/-- Any positively oriented two-ray cone with primitive integral endpoints
has a finite smooth subdivision; every inserted ray is strictly in the
original cone, verified by both boundary determinants. -/
theorem resolve_cone (u v : Ray) (hu : Primitive u) (hv : Primitive v)
    (hD : 0<det u v) : ∃ xs : List Ray, SmoothPath u xs v ∧
      ∀ z∈xs, 0<det u z ∧ 0<det z v := by
  by_cases h₁ : det u v=1
  · exact ⟨[],SmoothPath.nil _ _ h₁,by simp⟩
  · obtain ⟨w,hw,hdw,hwd,hsmall⟩ := split_singular hu hv (by omega)
    obtain ⟨xs,hs,hmem⟩ := resolve_cone w v hw hv hwd
    refine ⟨w::xs,SmoothPath.cons _ _ _ _ hdw hs,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with he|he
    · subst z; omega
    · obtain ⟨hl,hr⟩ := hmem z he
      have hpos : 0 < det u z * det w v := by
        rw [det_plucker]
        have hp1 := mul_pos (show 0<det u w by omega) hr
        have hp2 := mul_pos hD hl
        omega
      exact ⟨pos_of_mul_pos_left hpos hwd.le,hr⟩
termination_by (det u v).toNat
decreasing_by omega

#print axioms primitive_iff_gcd
#print axioms split_singular
#print axioms resolve_cone
end DouaiRankTwo


