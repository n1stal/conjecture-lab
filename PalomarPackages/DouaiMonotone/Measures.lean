module
public import Parallelepiped

@[expose] public section
namespace DouaiStellar
open Matrix Finset
variable {D : Type*} [Fintype D] [DecidableEq D]

def column (A:ZMat D) (j:D) : ZVec D := fun i=>A i j

noncomputable def rays (A:ZMat D) : Finset (ZVec D) := by
  classical exact univ.image (column A)

noncomputable def measure (A:ZMat D) (c:RVec D) (v:ZVec D) : ℝ := by
  classical exact ∑ j,if column A j=v then c j else 0

theorem column_injective (A:ZMat D) (h:A.det≠0) : Function.Injective (column A) := by
  intro i j he
  let e (r:D) : RVec D := fun p=>if p=r then 1 else 0
  have hr (r:D) : castMat A *ᵥ e r=castVec (column A r) := by
    ext p
    unfold Matrix.mulVec dotProduct e castVec castMat column
    have hh : ∀ q:D,(A p q:ℝ)*(if q=r then 1 else 0)=if q=r then (A p r:ℝ) else 0 := by
      intro q;by_cases hq:q=r<;>simp [hq]
    simp [hh]
  have hh : e i=e j := mulVec_injective A h (by change castMat A *ᵥ e i=castMat A *ᵥ e j;rw [hr,hr,he])
  by_contra hne
  have hv := congrFun hh i
  simp [e,hne] at hv

theorem measure_column (A:ZMat D) (h:A.det≠0) (c:RVec D) (j:D) :
    measure A c (column A j)=c j := by
  classical
  unfold measure
  have he : ∀ i:D,(if column A i=column A j then c i else 0)=if i=j then c j else 0 := by
    intro i
    by_cases hi:i=j
    · subst i;simp
    · have hne:column A i≠column A j := fun e=>hi (column_injective A h e)
      simp [hi,hne]
  simp [he]

omit [DecidableEq D] in
theorem measure_outside (A:ZMat D) (c:RVec D) {v:ZVec D} (hv:v∉rays A) :
    measure A c v=0 := by
  classical
  unfold measure
  apply sum_eq_zero
  intro i _
  have he : column A i≠v := fun he=>hv (by unfold rays;exact mem_image.mpr ⟨i,mem_univ _,he⟩)
  simp [he]

omit [DecidableEq D] in
theorem measure_nonneg (A:ZMat D) (c:RVec D) (hc:∀ j,0≤c j) (v:ZVec D) :
    0≤measure A c v := by
  classical
  unfold measure
  apply sum_nonneg
  intro i _
  split<;>simp [hc]

omit [DecidableEq D] in
theorem measure_positive_ray (A:ZMat D) (c:RVec D) (v:ZVec D)
    (h:0<measure A c v) : v∈rays A := by
  by_contra he
  rw [measure_outside A c he] at h
  exact (lt_irrefl _ h).elim

omit [DecidableEq D] in
theorem measure_add_smul (A:ZMat D) (c d:RVec D) (t:ℝ) (v:ZVec D) :
    measure A (fun i=>c i+t*d i) v=measure A c v+t*measure A d v := by
  classical
  unfold measure
  rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split<;>simp

/-- Coefficient measures of nonsingular matrices exactly encode their
linear combinations, independent of column order. -/
theorem rep_measure (A:ZMat D) (hA:A.det≠0) (c:RVec D) (i:D) :
    (castMat A *ᵥ c) i=∑ v∈rays A,measure A c v*(v i:ℝ) := by
  classical
  unfold rays
  rw [sum_image (fun _ _ _ _ he=>column_injective A hA he)]
  simp only [measure_column A hA]
  unfold Matrix.mulVec dotProduct
  apply sum_congr rfl
  intro j _
  change (A i j:ℝ)*c j=c j*(A i j:ℝ)
  ring

theorem rep_eq_of_measure_eq (A B:ZMat D) (hA:A.det≠0) (hB:B.det≠0)
    (c d:RVec D) (he:∀ v,measure A c v=measure B d v) :
    castMat A *ᵥ c=castMat B *ᵥ d := by
  classical
  ext i
  rw [rep_measure A hA,rep_measure B hB]
  have h1 : ∑ v∈rays A,measure A c v*(v i:ℝ)=
      ∑ v∈rays A∪rays B,measure A c v*(v i:ℝ) := by
    apply sum_subset subset_union_left
    intro v _ hv
    rw [measure_outside A c hv,zero_mul]
  have h2 : ∑ v∈rays B,measure B d v*(v i:ℝ)=
      ∑ v∈rays A∪rays B,measure B d v*(v i:ℝ) := by
    apply sum_subset subset_union_right
    intro v _ hv
    rw [measure_outside B d hv,zero_mul]
  rw [h1,h2]
  exact sum_congr rfl (fun v _=>by rw [he v])

theorem measure_basis (A:ZMat D) (hA:A.det≠0) (j:D) :
    measure A (fun i=>if i=j then 1 else 0) (column A j)=1 := by
  simp [measure_column A hA]

/-- A simplicial complete fan encoded by actual nonsingular integral
column matrices. Coherence says that nonnegative representations of a
point have identical positive ray coefficients (equivalent to the
common-face intersection property for independent columns). -/
structure MatrixFan (D:Type*) [Fintype D] [DecidableEq D] where
  cones : Finset (ZMat D)
  nonsingular : ∀ A∈cones,A.det≠0
  complete : ∀ x:RVec D,∃ A∈cones,∃ c:RVec D,(∀ j,0≤c j) ∧ castMat A *ᵥ c=x
  coherent : ∀ A∈cones,∀ B∈cones,∀ c d:RVec D,(∀ j,0≤c j)→(∀ j,0≤d j)→
    castMat A *ᵥ c=castMat B *ᵥ d → ∀ v,measure A c v=measure B d v

theorem basis_rep (A:ZMat D) (j:D) :
    castMat A *ᵥ (fun i=>if i=j then (1:ℝ) else 0)=castVec (column A j) := by
  ext p
  unfold Matrix.mulVec dotProduct castVec castMat column
  have hh : ∀ q:D,(A p q:ℝ)*(if q=j then 1 else 0)=if q=j then (A p j:ℝ) else 0 := by
    intro q;by_cases hq:q=j<;>simp [hq]
  simp [hh]

/-- A half-open fundamental box witness of an existing cone cannot
already be a generator of ANY cone of the complete fan. -/
theorem box_ray_new (F:MatrixFan D) (A:ZMat D) (hA:A∈F.cones)
    (w:ZVec D) (α:RVec D) (hn:∀ j,0≤α j ∧ α j<1)
    (hrep:castMat A *ᵥ α=castVec w) :
    ∀ B∈F.cones,w∉rays B := by
  classical
  intro B hB hw
  obtain ⟨j,_,he⟩ := mem_image.mp (show w∈univ.image (column B) from hw)
  have hco := F.coherent A hA B hB α (fun i=>if i=j then 1 else 0)
    (fun i=>(hn i).1) (by intro i;split<;>norm_num)
    (by rw [hrep,basis_rep,he]) w
  rw [← he,measure_basis B (F.nonsingular B hB)] at hco
  by_cases hwa:w∈rays A
  · obtain ⟨p,_,hp⟩ := mem_image.mp (show w∈univ.image (column A) from hwa)
    rw [he,←hp,measure_column A (F.nonsingular A hA)] at hco
    exact (not_le_of_gt (hn p).2) (le_of_eq hco.symm)
  · have hh := measure_outside A α hwa
    rw [←he] at hh
    rw [hh] at hco
    norm_num at hco

#print axioms box_ray_new
end DouaiStellar


