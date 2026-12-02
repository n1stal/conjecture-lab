module
public import LatticeParam

@[expose] public section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Matrix
variable {D:Type*} [Fintype D] [DecidableEq D]

/-- Every lattice point has a unique admissible assignment of natural
ray weights in a complete unimodular fan. -/
theorem allRayWeight_surj (G:MatrixFan D) (hG:∀ A∈G.cones,A.det.natAbs=1)
    (x:LV D) : ∃ c:↥(allRays G)→ℕ,Admissible G c ∧ latticeRep G c=x := by
  classical
  obtain ⟨A,hA,a,ha,he⟩:=G.complete (castVec x)
  obtain ⟨d,hd⟩:=integral_coords A (hG A hA) x a ha he
  let c:↥(allRays G)→ℕ:=fun r=>∑ j:D,if column A j=r.val then d j else 0
  have hsub:weightSupport G c⊆rays A := by
    intro r hr
    obtain ⟨hm,hp⟩:=(weightSupport_mem G c).mp hr
    by_contra hn
    have hz:c ⟨r,hm⟩=0 := by
      unfold c
      apply sum_eq_zero
      intro j _
      have hne:column A j≠r:=fun h=>hn (mem_image.mpr ⟨j,mem_univ _,h⟩)
      simp [hne]
    omega
  have hcd:∀ j:D,c ⟨column A j,ray_mem hA j⟩=d j := by
    intro j
    unfold c
    have hh:∀ i:D,(if column A i=column A j then d i else 0)=(if i=j then d j else 0) := by
      intro i
      by_cases hi:i=j
      · subst i;simp
      · have hne:column A i≠column A j:=fun e=>hi (column_injective A (G.nonsingular A hA) e)
        simp [hi,hne]
    simp [hh]
  refine ⟨c,⟨A,hA,hsub⟩,?_⟩
  rw [latticeRep_matrix G hA c hsub]
  simp_rw [hcd]
  have hcast:castVec (A *ᵥ fun j=>(d j:ℤ))=castVec x := by
    rw [cast_mulVec]
    have hh:castVec (fun j=>(d j:ℤ))=a := by
      funext j
      change ((d j:ℤ):ℝ)=a j
      exact_mod_cast hd j
    rw [hh,he]
  ext i
  have hh:=congrFun hcast i
  change ((A *ᵥ fun j=>(d j:ℤ)) i:ℝ)=(x i:ℝ) at hh
  exact_mod_cast hh

noncomputable def latticeEquiv (G:MatrixFan D)
    (hG:∀ A∈G.cones,A.det.natAbs=1) :
    {c:↥(allRays G)→ℕ//Admissible G c} ≃ LV D :=
  Equiv.ofBijective (fun c=>latticeRep G c.val) ⟨
    fun a b h=>Subtype.ext (allRayWeight_inj G a.property b.property h),
    fun x=>by
      obtain ⟨c,hc,he⟩:=allRayWeight_surj G hG x
      exact ⟨⟨c,hc⟩,he⟩⟩

theorem ReflexiveHV.height_latticeRep (P:ReflexiveHV D)
    (G:MatrixFan D) (hG:RefinesGeneral G P.radialFan)
    {c:↥(allRays G)→ℕ} (hc:Admissible G c):
    P.height (latticeRep G c)=∑ r:↥(allRays G),c r*P.height r.val := by
  classical
  obtain ⟨A,hA,hsub⟩:=hc
  rw [latticeRep_matrix G hA c hsub,P.height_linear_matrix G hG hA]
  let e:D→↥(allRays G):=fun j=>⟨column A j,ray_mem hA j⟩
  have hei:Function.Injective e:=fun _ _ h=>column_injective A (G.nonsingular A hA) (congrArg Subtype.val h)
  have hsum:∑ r∈(univ.image e),c r*P.height r.val=∑ j:D,c (e j)*P.height (e j).val :=
    sum_image (fun a _ b _ he=>hei he)
  have hz:∑ r∈(univ.image e),c r*P.height r.val=∑ r:↥(allRays G),c r*P.height r.val := by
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

theorem column_nonzero (A:ZMat D) (hn:A.det≠0) (j:D) : column A j≠0 := by
  classical
  intro he
  have hh:=basis_rep A j
  rw [he] at hh
  have hzero:castMat A *ᵥ (0:RV D)=castVec (0:LV D) := by ext i;simp [castVec]
  have hi:=mulVec_injective A hn (hh.trans hzero.symm)
  have hji:=congrFun hi j
  norm_num at hji

theorem ReflexiveHV.ray_height_pos (P:ReflexiveHV D) (G:MatrixFan D)
    (r:↥(allRays G)) : 0<P.height r.val := by
  classical
  obtain ⟨A,hA,hr⟩:=mem_biUnion.mp r.property
  obtain ⟨j,_,hj⟩:=mem_image.mp hr
  have hh:=P.heightZ_pos (column_nonzero A (G.nonsingular A hA) j)
  rw [hj,←P.int_height] at hh
  exact_mod_cast hh

#print axioms latticeEquiv
#print axioms ReflexiveHV.height_latticeRep
end DouaiBarycentric


