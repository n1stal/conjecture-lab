module
public import Measures

@[expose] public section
namespace DouaiStellar
open Matrix Finset
variable {D : Type*} [Fintype D] [DecidableEq D]

noncomputable def carrier (A:ZMat D) (α:RVec D) : Finset (ZVec D) := by
  classical
  exact (rays A).filter fun v=>0<measure A α v

omit [DecidableEq D] in
theorem mem_carrier (A:ZMat D) (α:RVec D) (v:ZVec D) :
    v∈carrier A α ↔ 0<measure A α v := by
  classical
  unfold carrier
  exact ⟨fun h=>(mem_filter.mp h).2,fun h=>mem_filter.mpr ⟨measure_positive_ray A α v h,h⟩⟩

theorem measure_box_bounds (A:ZMat D) (hA:A.det≠0) (α:RVec D)
    (hα:∀ j,0≤α j ∧ α j<1) (v:ZVec D) :
    0≤measure A α v ∧ measure A α v<1 := by
  classical
  by_cases hv:v∈rays A
  · obtain ⟨j,_,rfl⟩ := mem_image.mp (show v∈univ.image (column A) from hv)
    rw [measure_column A hA]
    exact hα j
  · rw [measure_outside A α hv]
    norm_num

noncomputable def transfer (A:ZMat D) (α:RVec D) (B:ZMat D) : RVec D :=
  fun j=>measure A α (column B j)

theorem measure_transfer (A B:ZMat D) (hB:B.det≠0) (α:RVec D)
    (hα:∀ j,0≤α j) (hsub:carrier A α⊆rays B) (v:ZVec D) :
    measure B (transfer A α B) v=measure A α v := by
  classical
  by_cases hv:v∈rays B
  · obtain ⟨j,_,rfl⟩ := mem_image.mp (show v∈univ.image (column B) from hv)
    rw [measure_column B hB]
    rfl
  · rw [measure_outside B _ hv]
    symm
    apply le_antisymm _ (measure_nonneg A α hα v)
    by_contra! h
    exact hv (hsub ((mem_carrier A α v).mpr h))

theorem transfer_rep (A B:ZMat D) (hA:A.det≠0) (hB:B.det≠0)
    (α:RVec D) (hα:∀ j,0≤α j) (hsub:carrier A α⊆rays B) :
    castMat B *ᵥ transfer A α B=castMat A *ᵥ α :=
  rep_eq_of_measure_eq B A hB hA _ _ (measure_transfer A B hB α hα hsub)

theorem transfer_positive (A B:ZMat D) (hA:A.det≠0) (α:RVec D)
    (hpos:∃ j,0<α j) (hsub:carrier A α⊆rays B) :
    ∃ j,0<transfer A α B j := by
  classical
  obtain ⟨i,hi⟩ := hpos
  have hcarrier : column A i∈carrier A α := (mem_carrier A α _).mpr (by rw [measure_column A hA];exact hi)
  obtain ⟨j,_,hj⟩ := mem_image.mp (show column A i∈univ.image (column B) from hsub hcarrier)
  exact ⟨j,by unfold transfer;rw [hj,measure_column A hA];exact hi⟩

/-- The original coordinate vector, expanded through a stellar
replacement. -/
def residual (j:D) (d:RVec D) : RVec D := fun i=>if i=j then 0 else d i

def expand (j:D) (α d:RVec D) : RVec D :=
  fun i=>residual j d i+d j*α i

omit [Fintype D] in
theorem expand_nonneg (j:D) (α d:RVec D)
    (hα:∀ i,0≤α i) (hd:∀ i,0≤d i) : ∀ i,0≤expand j α d i := by
  intro i
  unfold expand residual
  have h := mul_nonneg (hd j) (hα i)
  split<;>linarith [hd i]

theorem replace_expansion (A:ZMat D) (w:ZVec D) (j:D) (α d:RVec D)
    (hrep:castMat A *ᵥ α=castVec w) :
    castMat (A.updateCol j w) *ᵥ d=castMat A *ᵥ expand j α d := by
  classical
  rw [cast_updateCol]
  have hex : expand j α d = residual j d + d j • α := rfl
  rw [hex,Matrix.mulVec_add,Matrix.mulVec_smul,hrep]
  ext p
  simp only [Matrix.mulVec_apply,dotProduct,Matrix.row_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [←sum_erase_add univ (fun i=>(castMat A).updateCol j (castVec w) p i*d i) (mem_univ j)]
  rw [←sum_erase_add univ (fun i=>castMat A p i*residual j d i) (mem_univ j)]
  have he : ∀ i∈univ.erase j,(castMat A).updateCol j (castVec w) p i*d i=
      castMat A p i*residual j d i := by
    intro i hi
    have hne := (mem_erase.mp hi).1
    simp [hne,residual]
  rw [sum_congr rfl he]
  simp [residual,mul_comm]

/-- Coverage of a cone by its stellar sub-cones: choose the minimum
coefficient ratio over the positive carrier. -/
theorem covers_replace (A:ZMat D) (w:ZVec D) (α c:RVec D)
    (hrep:castMat A *ᵥ α=castVec w)
    (hα:∀ i,0≤α i) (hc:∀ i,0≤c i) (hpos:∃ j,0<α j) :
    ∃ j:D,0<α j ∧ ∃ d:RVec D,(∀ i,0≤d i) ∧
      castMat (A.updateCol j w) *ᵥ d=castMat A *ᵥ c := by
  classical
  let T := univ.filter fun j:D=>0<α j
  have hT : T.Nonempty := by
    obtain ⟨j,hj⟩ := hpos
    exact ⟨j,by simp [T,hj]⟩
  obtain ⟨j,hj,hmin⟩ := exists_min_image T (fun i=>c i/α i) hT
  have hjp : 0<α j := (mem_filter.mp hj).2
  let t : ℝ := c j/α j
  have ht : 0≤t := div_nonneg (hc j) hjp.le
  let d : RVec D := fun i=>if i=j then t else c i-t*α i
  have hdn : ∀ i,0≤d i := by
    intro i
    unfold d
    by_cases he:i=j
    · simp [he,ht]
    · rw [ite_eq_right he]
      by_cases hpi:0<α i
      · have hi : i∈T := by simp [T,hpi]
        have hh := (le_div_iff₀ hpi).mp (hmin i hi)
        change t*α i≤c i at hh
        linarith
      · have hz:α i=0 := le_antisymm (le_of_not_gt hpi) (hα i)
        simp [hz,hc]
  have hce : expand j α d=c := by
    ext i
    unfold expand residual d
    by_cases hi:i=j
    · subst i
      simp [t,div_mul_cancel₀ _ (ne_of_gt hjp)]
    · simp [hi]
  exact ⟨j,hjp,d,hdn,by rw [replace_expansion A w j α d hrep,hce]⟩

#print axioms transfer_rep
#print axioms covers_replace
end DouaiStellar


