module
public import Coefficients
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace DouaiStar
open DouaiRankTwo Finset

abbrev Coord (k : Nat) := Fin k ⊕ Bool
abbrev ZVec (k : Nat) := Coord k → ℤ
abbrev RVec (k : Nat) := Coord k → ℝ

def castV {k : Nat} (u : ZVec k) : RVec k := fun j=>u j

def dotZ {k : Nat} (u v : ZVec k) : ℤ := ∑ j,u j*v j

def dotR {k : Nat} (u : ZVec k) (v : RVec k) : ℝ := ∑ j,(u j:ℝ)*v j

def combo {I : Type*} {k : Nat} (rays : I→ZVec k) (σ : Finset I) (a : I→ℝ) :
    RVec k := fun j=>∑ r∈σ,a r*(rays r j:ℝ)

def projZ {k : Nat} (u : ZVec k) : Ray := (u (.inr false),u (.inr true))
def projR {k : Nat} (v : RVec k) : RRay := (v (.inr false),v (.inr true))

def basisVec {k : Nat} (i : Fin k) : ZVec k := fun j=>if j=.inl i then 1 else 0

/-- A finite complete smooth simplicial fan in explicit integral basis
coordinates. Dual coordinate functions are the integer inverse basis
rows. The intersection condition is exactly that the overlap of two
closed cones is their common face: a ray with a positive coefficient
in one cone must belong to the other. -/
structure Fan (I : Type*) (k : Nat) [DecidableEq I] where
  ray : I→ZVec k
  maxCones : Finset (Finset I)
  dual : Finset I→I→ZVec k
  card : ∀ σ∈maxCones,σ.card=k+2
  dual_pair : ∀ σ∈maxCones,∀ a∈σ,∀ b∈σ,
    dotZ (dual σ a) (ray b) = if a=b then 1 else 0
  reconstruct : ∀ σ∈maxCones,∀ x : RVec k,
    combo ray σ (fun a=>dotR (dual σ a) x)=x
  complete : ∀ x : RVec k,∃ σ∈maxCones,∃ c : I→ℝ,
    (∀ a∈σ,0≤c a) ∧ combo ray σ c=x
  intersection : ∀ σ∈maxCones,∀ τ∈maxCones,∀ c d : I→ℝ,
    (∀ a∈σ,0≤c a) → (∀ b∈τ,0≤d b) →
    combo ray σ c=combo ray τ d → ∀ a∈σ,0<c a → a∈τ

/-- Chosen codimension-two face, in coordinates adapted to one
unimodular cone containing it. Its k generators are the first k
standard basis vectors. -/
structure Face (I : Type*) (k : Nat) [DecidableEq I] (F : Fan I k) where
  rho : Finset I
  base : Fin k→I
  base_inj : Function.Injective base
  base_range : univ.image base=rho
  base_ray : ∀ i,F.ray (base i)=basisVec i
  containing : ∃ σ∈F.maxCones,rho⊆σ

variable {I : Type*} [DecidableEq I] {k : Nat}

theorem dot_cast (u v : ZVec k) : dotR u (castV v)=(dotZ u v:ℝ) := by
  simp [dotR,dotZ,castV]

omit [DecidableEq I] in
theorem dot_combo (ray : I→ZVec k) (σ : Finset I) (a : I→ℝ) (u : ZVec k) :
    dotR u (combo ray σ a)=∑ r∈σ,a r*dotR u (castV (ray r)) := by
  unfold dotR combo castV
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro j _
  ring

theorem dot_add_smul (u : ZVec k) (x y : RVec k) (c : ℝ) :
    dotR u (fun j=>x j+c*y j)=dotR u x+c*dotR u y := by
  unfold dotR
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

theorem Fan.coeff_combo (F : Fan I k) {σ : Finset I} (hσ : σ∈F.maxCones)
    {a : I} (ha : a∈σ) (c : I→ℝ) :
    dotR (F.dual σ a) (combo F.ray σ c)=c a := by
  rw [dot_combo]
  have h : ∀ b∈σ,c b*dotR (F.dual σ a) (castV (F.ray b))=
      if b=a then c a else 0 := by
    intro b hb
    rw [dot_cast,F.dual_pair σ hσ a ha b hb]
    by_cases he:b=a
    · subst b; simp
    · have hn:a≠b := Ne.symm he
      simp [he,hn]
  rw [sum_congr rfl h]
  simp [ha]

theorem Face.base_mem {F : Fan I k} (R : Face I k F) (i : Fin k) : R.base i∈R.rho := by
  rw [← R.base_range]
  exact mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem Face.mem_base {F : Fan I k} (R : Face I k F) {r : I} (hr : r∈R.rho) :
    ∃ i,R.base i=r := by
  rw [← R.base_range] at hr
  obtain ⟨i,_,hi⟩ := mem_image.mp hr
  exact ⟨i,hi⟩

theorem Face.rho_card {F : Fan I k} (R : Face I k F) : R.rho.card=k := by
  rw [← R.base_range,card_image_of_injective _ R.base_inj,card_univ,Fintype.card_fin]

theorem Face.proj_base_zero {F : Fan I k} (R : Face I k F) {r : I} (hr : r∈R.rho) :
    projZ (F.ray r)=(0,0) := by
  obtain ⟨i,rfl⟩ := R.mem_base hr
  simp [R.base_ray,projZ,basisVec]

theorem Face.dual_extra_annihilates {F : Fan I k} (R : Face I k F)
    {σ : Finset I} (hσ : σ∈F.maxCones) (hrho : R.rho⊆σ)
    {a : I} (ha : a∈σ) (hna : a∉R.rho) (i : Fin k) :
    F.dual σ a (.inl i)=0 := by
  have hb := R.base_mem i
  have hne : a≠R.base i := fun e=>hna (e.symm ▸ hb)
  have he := F.dual_pair σ hσ a ha (R.base i) (hrho hb)
  rw [R.base_ray] at he
  have hd : dotZ (F.dual σ a) (basisVec i)=F.dual σ a (.inl i) := by
    unfold dotZ basisVec
    have hf : ∀ j : Coord k,F.dual σ a j*(if j=.inl i then 1 else 0)=
        if j=.inl i then F.dual σ a (.inl i) else 0 := by
      intro j;by_cases hj:j=.inl i<;>simp [hj]
    simp [hf]
  simpa [hd,hne] using he

theorem dotZ_proj_of_annihilates (u v : ZVec k) (h : ∀ i,u (.inl i)=0) :
    dotZ u v=u (.inr false)*(projZ v).1+u (.inr true)*(projZ v).2 := by
  unfold dotZ projZ
  rw [Fintype.sum_sum_type]
  simp [h,add_comm]

theorem Face.extra_pair {F : Fan I k} (R : Face I k F) {σ : Finset I}
    (hσ : σ∈F.maxCones) (hrho : R.rho⊆σ) :
    ∃ a b, a≠b ∧ a∉R.rho ∧ b∉R.rho ∧ σ=R.rho∪{a,b} := by
  have hc : (σ\R.rho).card=2 := by
    rw [card_sdiff_of_subset hrho,F.card σ hσ,R.rho_card]
    omega
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp hc
  have hau : a∈σ\R.rho := by rw [he];simp
  have hbu : b∈σ\R.rho := by rw [he];simp
  refine ⟨a,b,hab,(mem_sdiff.mp hau).2,(mem_sdiff.mp hbu).2,?_⟩
  rw [← he]
  ext x
  simp only [mem_union,mem_sdiff]
  constructor
  · intro hx; by_cases he:x∈R.rho
    · exact Or.inl he
    · exact Or.inr ⟨hx,he⟩
  · rintro (hx|⟨hx,_⟩)
    · exact hrho hx
    · exact hx

/-- For any containing cone, the two extra rays project to an integral
unimodular basis of the quotient. This is proved from duality, not
assumed as separate quotient-fan smoothness. -/
theorem Face.proj_det_unit {F : Fan I k} (R : Face I k F) {σ : Finset I}
    (hσ : σ∈F.maxCones) (hrho : R.rho⊆σ)
    {a b : I} (hab : a≠b) (ha : a∈σ) (hb : b∈σ)
    (hna : a∉R.rho) (hnb : b∉R.rho) :
    det (projZ (F.ray a)) (projZ (F.ray b))=1 ∨
    det (projZ (F.ray a)) (projZ (F.ray b))= -1 := by
  let A := projZ (F.ray a)
  let B := projZ (F.ray b)
  let C := projZ (F.dual σ a)
  let D := projZ (F.dual σ b)
  have ha0 := R.dual_extra_annihilates hσ hrho ha hna
  have hb0 := R.dual_extra_annihilates hσ hrho hb hnb
  have hAA : C.1*A.1+C.2*A.2=1 := by
    have hh := dotZ_proj_of_annihilates (F.dual σ a) (F.ray a) ha0
    rw [F.dual_pair σ hσ a ha a ha] at hh
    simpa [A,B,C,D,projZ] using hh.symm
  have hAB : C.1*B.1+C.2*B.2=0 := by
    have hh := dotZ_proj_of_annihilates (F.dual σ a) (F.ray b) ha0
    rw [F.dual_pair σ hσ a ha b hb] at hh
    simpa [A,B,C,D,projZ,hab] using hh.symm
  have hBA : D.1*A.1+D.2*A.2=0 := by
    have hh := dotZ_proj_of_annihilates (F.dual σ b) (F.ray a) hb0
    rw [F.dual_pair σ hσ b hb a ha] at hh
    simpa [A,B,C,D,projZ,hab.symm] using hh.symm
  have hBB : D.1*B.1+D.2*B.2=1 := by
    have hh := dotZ_proj_of_annihilates (F.dual σ b) (F.ray b) hb0
    rw [F.dual_pair σ hσ b hb b hb] at hh
    simpa [A,B,C,D,projZ] using hh.symm
  have he : det A B*det C D = (C.1*A.1+C.2*A.2)*(D.1*B.1+D.2*B.2)-
      (C.1*B.1+C.2*B.2)*(D.1*A.1+D.2*A.2) := by unfold det;ring
  rw [hAA,hAB,hBA,hBB] at he
  norm_num at he
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp he with h|h
  · exact Or.inl h.1
  · exact Or.inr h.1

#print axioms Face.proj_det_unit
end DouaiStar


