module
public import Expand

@[expose] public section
namespace DouaiStellar
open Matrix Finset
variable {D : Type*} [Fintype D] [DecidableEq D]

noncomputable def localCones (A:ZMat D) (α:RVec D) (w:ZVec D) (B:ZMat D) :
    Finset (ZMat D) := by
  classical
  exact if carrier A α⊆rays B then
    (univ.filter (fun j:D=>0<transfer A α B j)).image (fun j=>B.updateCol j w)
  else {B}

theorem local_mem (A:ZMat D) (α:RVec D) (w:ZVec D) (B M:ZMat D) :
    M∈localCones A α w B ↔ LocalRefinement A α w B M := by
  classical
  unfold localCones
  by_cases h:carrier A α⊆rays B
  · rw [ite_eq_left h]
    constructor
    · intro hm
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
      exact .replace j h (mem_filter.mp hj).2
    · intro hr
      cases hr with
      | keep hn => exact (hn h).elim
      | replace j hsub hj => exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
  · rw [ite_eq_right h]
    constructor
    · intro hm
      simp only [mem_singleton] at hm
      subst M
      exact .keep h
    · intro hr
      cases hr with
      | keep _ => simp
      | replace _ hsub _ => exact (h hsub).elim

noncomputable def refinedCones (F:MatrixFan D) (A:ZMat D) (α:RVec D) (w:ZVec D) :
    Finset (ZMat D) := by
  classical
  exact F.cones.biUnion (localCones A α w)

theorem refined_mem (F:MatrixFan D) (A:ZMat D) (α:RVec D) (w:ZVec D) (M:ZMat D) :
    M∈refinedCones F A α w ↔ ∃ B∈F.cones,LocalRefinement A α w B M := by
  classical
  unfold refinedCones
  constructor
  · intro hm
    obtain ⟨B,hB,hM⟩ := mem_biUnion.mp hm
    exact ⟨B,hB,(local_mem A α w B M).mp hM⟩
  · rintro ⟨B,hB,hM⟩
    exact mem_biUnion.mpr ⟨B,hB,(local_mem A α w B M).mpr hM⟩

theorem LocalRefinement.det_bound {A B M:ZMat D} {α:RVec D} {w:ZVec D}
    (h:LocalRefinement A α w B M)
    (hA:A.det≠0) (hB:B.det≠0)
    (hα:∀ j,0≤α j ∧ α j<1)
    (hrep:castMat A *ᵥ α=castVec w) :
    M.det≠0 ∧ M.det.natAbs≤B.det.natAbs ∧
      (M.det.natAbs=B.det.natAbs → M=B ∧ ¬carrier A α⊆rays B) := by
  cases h with
  | keep hn => exact ⟨hB,le_rfl,fun _=>⟨rfl,hn⟩⟩
  | replace j hsub hj =>
    have hβrep := (transfer_rep A B hA hB α (fun j=>(hα j).1) hsub).trans hrep
    have hb1 := (measure_box_bounds A hA α hα (column B j)).2
    have hd := det_replace_smaller B j w (transfer A α B) hB hβrep hj hb1
    refine ⟨?_,hd.2.le,fun he=>(ne_of_lt hd.2 he).elim⟩
    intro hz
    rw [hz] at hd
    norm_num at hd

/-- A single stellar operation is an actual complete simplicial fan.
No coverage or common-face invariant is assumed for its outputs. -/
noncomputable def stellarStep (F:MatrixFan D) (A:ZMat D) (hA:A∈F.cones)
    (w:ZVec D) (α:RVec D) (hα:∀ j,0≤α j ∧ α j<1)
    (hpos:∃ j,0<α j) (hrep:castMat A *ᵥ α=castVec w) : MatrixFan D where
  cones := refinedCones F A α w
  nonsingular := by
    intro M hM
    obtain ⟨B,hB,hm⟩ := (refined_mem F A α w M).mp hM
    exact (hm.det_bound (F.nonsingular A hA) (F.nonsingular B hB) hα hrep).1
  complete := by
    intro x
    obtain ⟨B,hB,c,hc,hce⟩ := F.complete x
    by_cases hs:carrier A α⊆rays B
    · have hβrep := (transfer_rep A B (F.nonsingular A hA) (F.nonsingular B hB)
          α (fun j=>(hα j).1) hs).trans hrep
      have hβpos := transfer_positive A B (F.nonsingular A hA) α hpos hs
      obtain ⟨j,hj,d,hd,he⟩ := covers_replace B w (transfer A α B) c hβrep
        (fun j=>measure_nonneg A α (fun i=>(hα i).1) _) hc hβpos
      exact ⟨B.updateCol j w,(refined_mem F A α w _).mpr ⟨B,hB,.replace j hs hj⟩,
        d,hd,he.trans hce⟩
    · exact ⟨B,(refined_mem F A α w _).mpr ⟨B,hB,.keep hs⟩,c,hc,hce⟩
  coherent := by
    intro M hM N hN d e hd he hde
    obtain ⟨B,hB,hm⟩ := (refined_mem F A α w M).mp hM
    obtain ⟨C,hC,hn⟩ := (refined_mem F A α w N).mp hN
    have hw := box_ray_new F A hA w α hα hrep
    obtain ⟨X⟩ := hm.expand (F.nonsingular A hA) (F.nonsingular B hB)
      (fun j=>(hα j).1) (hw B hB) hrep d hd
    obtain ⟨Y⟩ := hn.expand (F.nonsingular A hA) (F.nonsingular C hC)
      (fun j=>(hα j).1) (hw C hC) hrep e he
    have heq := X.rep.trans (hde.trans Y.rep.symm)
    exact X.coherent Y hd he (F.coherent B hB C hC X.c Y.c X.nonneg Y.nonneg heq)

/-- A refinement means every new maximal closed cone is contained in an
original maximal closed cone, with explicit nonnegative coordinates. -/
def Refines (G F:MatrixFan D) : Prop :=
  ∀ M∈G.cones,∃ B∈F.cones,∀ d:RVec D,(∀ j,0≤d j)→
    ∃ c:RVec D,(∀ j,0≤c j) ∧ castMat B *ᵥ c=castMat M *ᵥ d

theorem Refines.refl (F:MatrixFan D) : Refines F F := by
  intro M hM
  refine ⟨M,hM,?_⟩
  intro d hd
  exact ⟨d,hd,rfl⟩

theorem Refines.trans {F G H:MatrixFan D} (h1:Refines F G) (h2:Refines G H) :
    Refines F H := by
  intro M hM
  obtain ⟨B,hB,hc⟩ := h1 M hM
  obtain ⟨C,hC,hf⟩ := h2 B hB
  refine ⟨C,hC,?_⟩
  intro d hd
  obtain ⟨c,hcn,hce⟩ := hc d hd
  obtain ⟨e,hen,hee⟩ := hf c hcn
  exact ⟨e,hen,hee.trans hce⟩

theorem stellar_refines (F:MatrixFan D) (A:ZMat D) (hA:A∈F.cones)
    (w:ZVec D) (α:RVec D) (hα:∀ j,0≤α j ∧ α j<1)
    (hpos:∃ j,0<α j) (hrep:castMat A *ᵥ α=castVec w) :
    Refines (stellarStep F A hA w α hα hpos hrep) F := by
  intro M hM
  obtain ⟨B,hB,hm⟩ := (refined_mem F A α w M).mp hM
  have hw := box_ray_new F A hA w α hα hrep
  refine ⟨B,hB,?_⟩
  intro d hd
  obtain ⟨X⟩ := hm.expand (F.nonsingular A hA) (F.nonsingular B hB)
    (fun j=>(hα j).1) (hw B hB) hrep d hd
  exact ⟨X.c,X.nonneg,X.rep⟩

#print axioms stellarStep
#print axioms stellar_refines
end DouaiStellar


