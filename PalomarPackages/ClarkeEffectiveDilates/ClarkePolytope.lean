module
public import ClarkeActual
@[expose] public section
namespace ClarkeDilates
open scoped BigOperators
noncomputable section
open Finset

def polytope : Set (Fin 7→ℝ) := convexHull ℝ (Set.range (rays ℝ))

theorem rays_height (i:Fin 8):rays ℝ i 6=1 := by
  fin_cases i <;> rfl

theorem cone_height {z:Fin 7→ℝ}{a:Fin 8→ℝ}
    (h:∀j,z j=∑i,a i*rays ℝ i j):z 6=∑i,a i := by
  rw [h 6]
  simp only [rays_height,mul_one]

theorem polytope_eq_slice :
    polytope={z | cone z ∧ z 6=1} := by
  classical
  ext z
  constructor
  · intro hz
    rw [polytope,convexHull_range_eq_exists_affineCombination] at hz
    obtain ⟨s,w,hw,hs,he⟩:=hz
    let a:Fin 8→ℝ:=fun i=>if i∈s then w i else 0
    have ha:∀i,0≤a i := by intro i; dsimp [a]; split_ifs with hi <;> simp_all
    have hsum:∑i,a i=1 := by
      rw [←hs]
      unfold a
      rw [←sum_filter]
      simp
    have hh:∀j,z j=∑i,a i*rays ℝ i j := by
      intro j
      rw [←he,Finset.affineCombination_eq_linear_combination _ _ _ hs]
      change (∑ i∈s,w i • rays ℝ i) j=_
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      unfold a
      simp_rw [ite_mul,zero_mul]
      rw [←sum_filter]
      simp
    exact ⟨⟨a,ha,hh⟩,(cone_height hh).trans hsum⟩
  · rintro ⟨⟨a,ha,hz⟩,h1⟩
    apply mem_convexHull_of_exists_fintype a (rays ℝ) ha
    · exact (cone_height hz).symm.trans h1
    · intro i
      exact Set.mem_range_self i
    · funext j
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      exact (hz j).symm

theorem cone_dilate {z:Fin 7→ℝ} {k:ℝ} (hk:0<k) :
    cone z ∧ z 6=k ↔ ∃ y∈polytope,z=k • y := by
  constructor
  · rintro ⟨⟨a,ha,hz⟩,hh⟩
    let y:Fin 7→ℝ:=fun j=>z j/k
    refine ⟨y,?_,?_⟩
    · rw [polytope_eq_slice]
      refine ⟨⟨fun i=>a i/k,fun i=>div_nonneg (ha i) hk.le,?_⟩,?_⟩
      · intro j
        dsimp [y]
        rw [hz j,div_eq_mul_inv,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      · simp [y,hh,hk.ne']
    · funext j
      change z j = k*(z j/k)
      rw [mul_comm,div_mul_cancel₀ _ hk.ne']
  · rintro ⟨y,hy,rfl⟩
    rw [polytope_eq_slice] at hy
    obtain ⟨⟨a,ha,he⟩,hh⟩:=hy
    constructor
    · refine ⟨fun i=>k*a i,fun i=>mul_nonneg hk.le (ha i),?_⟩
      intro j
      simp only [Pi.smul_apply,smul_eq_mul,he,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    · simp [Pi.smul_apply,smul_eq_mul,hh]

theorem cone_zero_height {z:Fin 7→ℝ}(hc:cone z)(h:z 6=0):z=0 := by
  obtain ⟨a,ha,he⟩:=hc
  have hsum:∑i,a i=0 := (cone_height he).symm.trans h
  have hz:∀i,a i=0 := by
    intro i
    have hi : a i≤∑j,a j := Finset.single_le_sum (fun j _=>ha j) (Finset.mem_univ i)
    rw [hsum] at hi
    exact le_antisymm hi (ha i)
  funext j
  simp [he,hz]

/-- Every counted lattice point really is in the ordinary dilate of the
convex hull of the eight integer rays, with no replacement model. -/
theorem latticeCone_eq_polytope (z:Fin 7→ℤ)(k:ℕ)(hk:0<k):
    cone (fun j=>(z j:ℝ)) ∧ z 6=(k:ℤ) ↔
      ∃ y∈polytope,(fun j=>(z j:ℝ))=(k:ℝ) • y := by
  rw [←cone_dilate (by exact_mod_cast hk:0<(k:ℝ))]
  constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨h1,by exact_mod_cast h2⟩

end
end ClarkeDilates
