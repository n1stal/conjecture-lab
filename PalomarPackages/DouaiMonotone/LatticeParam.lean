module
public import Height

@[expose] public section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Matrix
variable {D:Type*} [Fintype D] [DecidableEq D]

noncomputable def allRays (G:MatrixFan D) : Finset (LV D) :=
  G.cones.biUnion rays

theorem ray_mem {G:MatrixFan D} {A:ZMat D} (hA:A∈G.cones) (j:D) :
    column A j∈allRays G := by
  classical
  exact mem_biUnion.mpr ⟨A,hA,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩

noncomputable def weightSupport (G:MatrixFan D) (c:↥(allRays G)→ℕ) : Finset (LV D) :=
  ((allRays G).attach.filter fun r=>0<c r).image Subtype.val

theorem weightSupport_mem (G:MatrixFan D) (c:↥(allRays G)→ℕ) {r:LV D} :
    r∈weightSupport G c ↔ ∃ h:r∈allRays G,0<c ⟨r,h⟩ := by
  classical
  unfold weightSupport
  constructor
  · intro h
    obtain ⟨q,hq,rfl⟩:=mem_image.mp h
    exact ⟨q.property,(mem_filter.mp hq).2⟩
  · rintro ⟨h,hpos⟩
    exact mem_image.mpr ⟨⟨r,h⟩,mem_filter.mpr ⟨mem_attach _ _,hpos⟩,rfl⟩

def Admissible (G:MatrixFan D) (c:↥(allRays G)→ℕ) : Prop :=
  ∃ A∈G.cones,weightSupport G c⊆rays A

noncomputable def latticeRep (G:MatrixFan D) (c:↥(allRays G)→ℕ) : LV D :=
  fun i=>∑ r:↥(allRays G),(c r:ℤ)*r.val i

theorem latticeRep_matrix (G:MatrixFan D) {A:ZMat D} (hA:A∈G.cones)
    (c:↥(allRays G)→ℕ) (hsub:weightSupport G c⊆rays A) :
    latticeRep G c=A *ᵥ fun j=>(c ⟨column A j,ray_mem hA j⟩:ℤ) := by
  classical
  ext i
  change (∑ r:↥(allRays G),(c r:ℤ)*r.val i)=∑ j:D,A i j*(c ⟨column A j,ray_mem hA j⟩:ℤ)
  let e:D→↥(allRays G):=fun j=>⟨column A j,ray_mem hA j⟩
  have hei:Function.Injective e:=fun _ _ h=>column_injective A (G.nonsingular A hA) (congrArg Subtype.val h)
  have hsum:∑ r∈(univ.image e), (c r:ℤ)*r.val i=∑ j:D,(c (e j):ℤ)*(e j).val i := by
    exact sum_image (fun a _ b _ he=>hei he)
  have hz:∑ r∈(univ.image e), (c r:ℤ)*r.val i=∑ r:↥(allRays G),(c r:ℤ)*r.val i := by
    apply sum_subset (subset_univ _)
    intro r _ hr
    have heq:c r=0 := by
      by_contra hh
      have hm := hsub ((weightSupport_mem G c).mpr ⟨r.property,Nat.pos_of_ne_zero hh⟩)
      obtain ⟨j,_,hj⟩:=mem_image.mp hm
      apply hr
      exact mem_image.mpr ⟨j,mem_univ _,Subtype.ext hj⟩
    simp [heq]
  rw [←hz,hsum]
  apply sum_congr rfl
  intro j _
  change (c (e j):ℤ)*A i j=A i j*(c ⟨column A j,ray_mem hA j⟩:ℤ)
  exact mul_comm _ _

/-- Real coordinates of an integral point in a unimodular cone are
nonnegative integers. -/
theorem integral_coords (A:ZMat D) (h:A.det.natAbs=1)
    (x:LV D) (c:RV D) (hc:∀ j,0≤c j) (he:castMat A *ᵥ c=castVec x) :
    ∃ d:D→ℕ,∀ j,(d j:ℝ)=c j := by
  have hunit:IsUnit A.det := Int.isUnit_iff_natAbs_eq.mpr h
  let d0:LV D:=A⁻¹ *ᵥ x
  have hd:castVec d0=c := by
    rw [show d0=A⁻¹ *ᵥ x from rfl,cast_mulVec,←he,mulVec_mulVec,←castMat_mul,nonsing_inv_mul _ hunit,castMat_one,one_mulVec]
  let d:D→ℕ:=fun j=>(d0 j).toNat
  refine ⟨d,?_⟩
  intro j
  have hdn:0≤d0 j := by
    have heq:=congrFun hd j
    change (d0 j:ℝ)=c j at heq
    have hnn:=hc j
    rw [←heq] at hnn
    exact_mod_cast hnn
  have hcast:((d j:ℕ):ℤ)=d0 j := by exact Int.toNat_of_nonneg hdn
  have hey := congrFun hd j
  change (d0 j:ℝ)=c j at hey
  rw [←hcast] at hey
  simpa using hey

theorem allRayWeight_inj (G:MatrixFan D)
    {c d:↥(allRays G)→ℕ} (hc:Admissible G c) (hd:Admissible G d)
    (he:latticeRep G c=latticeRep G d) : c=d := by
  classical
  obtain ⟨A,hA,hs⟩:=hc
  obtain ⟨B,hB,ht⟩:=hd
  let a:RV D:=fun j=>c ⟨column A j,ray_mem hA j⟩
  let b:RV D:=fun j=>d ⟨column B j,ray_mem hB j⟩
  have heq:castMat A *ᵥ a=castMat B *ᵥ b := by
    rw [latticeRep_matrix G hA c hs,latticeRep_matrix G hB d ht] at he
    have hh:=congrArg castVec he
    rw [cast_mulVec,cast_mulVec] at hh
    convert hh using 1 <;> congr 1
  have hco:=G.coherent A hA B hB a b (fun _=>Nat.cast_nonneg _) (fun _=>Nat.cast_nonneg _) heq
  funext r
  have hmeasure:∀ (M:ZMat D) (hM:M∈G.cones) (w:↥(allRays G)→ℕ),
      weightSupport G w⊆rays M →
      measure M (fun j=>(w ⟨column M j,ray_mem hM j⟩:ℝ)) r.val=(w r:ℝ) := by
    intro M hM w hsub
    by_cases hr:r.val∈rays M
    · obtain ⟨j,_,hj⟩:=mem_image.mp hr
      calc
        _ = measure M (fun j=>(w ⟨column M j,ray_mem hM j⟩:ℝ)) (column M j) := by rw [hj]
        _ = (w ⟨column M j,ray_mem hM j⟩:ℝ) := measure_column M (G.nonsingular M hM) _ j
        _ = (w r:ℝ) := congrArg (fun z:↥(allRays G)=>(w z:ℝ)) (Subtype.ext hj)
    · rw [measure_outside _ _ hr]
      have hz:w r=0 := by
        by_contra hh
        exact hr (hsub ((weightSupport_mem G w).mpr ⟨r.property,Nat.pos_of_ne_zero hh⟩))
      simp [hz]
  have hh:=hco r.val
  change measure A (fun j=>(c ⟨column A j,ray_mem hA j⟩:ℝ)) r.val=
    measure B (fun j=>(d ⟨column B j,ray_mem hB j⟩:ℝ)) r.val at hh
  rw [hmeasure A hA c hs,hmeasure B hB d ht] at hh
  exact_mod_cast hh

#print axioms integral_coords
#print axioms allRayWeight_inj
end DouaiBarycentric


