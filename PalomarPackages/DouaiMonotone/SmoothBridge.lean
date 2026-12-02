module
public import SmoothRefinement
public import CanonicalWall

@[expose] public section
namespace DouaiStellar
open Matrix Finset

abbrev Dim (k:Nat) := DouaiStar.Coord k

theorem castMat_mul {D:Type*} [Fintype D] (A B:ZMat D) :
    castMat (A*B)=castMat A*castMat B := by
  ext i j
  simp [castMat,Matrix.mul_apply]

theorem castMat_one {D:Type*} [DecidableEq D] :
    castMat (1:ZMat D)=1 := by
  ext i j
  by_cases h:i=j <;> simp [castMat,Matrix.one_apply,h]

noncomputable def coneSets {k:Nat} (F:MatrixFan (Dim k)) : Finset (Finset (ZVec (Dim k))) :=
  F.cones.image rays

noncomputable def representative {k:Nat} (F:MatrixFan (Dim k)) (σ:Finset (ZVec (Dim k))) :
    ZMat (Dim k) := by
  classical
  exact if h:∃ A∈F.cones,rays A=σ then Classical.choose h else 1

theorem representative_spec {k:Nat} (F:MatrixFan (Dim k)) {σ:Finset (ZVec (Dim k))}
    (hσ:σ∈coneSets F) : representative F σ∈F.cones ∧ rays (representative F σ)=σ := by
  classical
  have h : ∃ A∈F.cones,rays A=σ := mem_image.mp hσ
  unfold representative
  rw [dite_eq_left h]
  exact Classical.choose_spec h

noncomputable def colIndex {k:Nat} (A:ZMat (Dim k)) (r:ZVec (Dim k)) : Dim k := by
  classical
  exact if h:∃ j,column A j=r then Classical.choose h else .inr false

theorem colIndex_spec {k:Nat} (A:ZMat (Dim k)) {r:ZVec (Dim k)} (hr:r∈rays A) :
    column A (colIndex A r)=r := by
  classical
  obtain ⟨j,_,he⟩ := mem_image.mp (show r∈univ.image (column A) from hr)
  let h : ∃ j,column A j=r := ⟨j,he⟩
  unfold colIndex
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem col_mem_rays {k:Nat} (A:ZMat (Dim k)) (j:Dim k) : column A j∈rays A := by
  classical exact mem_image.mpr ⟨j,mem_univ _,rfl⟩

theorem colIndex_column {k:Nat} (A:ZMat (Dim k)) (hA:A.det≠0) (j:Dim k) :
    colIndex A (column A j)=j :=
  column_injective A hA (colIndex_spec A (col_mem_rays A j))

/-- Translate ray-labelled coefficients into the matrix's column
coordinates. -/
theorem combo_matrix {k:Nat} (A:ZMat (Dim k)) (hA:A.det≠0)
    (c:ZVec (Dim k)→ℝ) :
    DouaiStar.combo id (rays A) c=castMat A *ᵥ (fun j=>c (column A j)) := by
  classical
  ext i
  unfold DouaiStar.combo
  rw [rays,sum_image (fun a _ b _ he=>column_injective A hA he)]
  unfold Matrix.mulVec dotProduct
  apply sum_congr rfl
  intro j _
  change c (column A j)*(A i j:ℝ)=(A i j:ℝ)*c (column A j)
  ring

noncomputable def dualRow {k:Nat} (F:MatrixFan (Dim k)) (σ:Finset (ZVec (Dim k)))
    (r:ZVec (Dim k)) : ZVec (Dim k) :=
  fun j=>(representative F σ)⁻¹ (colIndex (representative F σ) r) j

/-- Deduplicate the smooth matrix fan's column bases to obtain exactly
the ray-set fan model used in the quotient-star formalization. Actual
integer inverse rows, completeness and face intersection all proved. -/
noncomputable def smoothMatrixFanToFan {k:Nat} (F:MatrixFan (Dim k))
    (hs:∀ A∈F.cones,A.det.natAbs=1) : DouaiStar.Fan (ZVec (Dim k)) k where
  ray := id
  maxCones := coneSets F
  dual := dualRow F
  card := by
    intro σ hσ
    let A := representative F σ
    have hA := representative_spec F hσ
    rw [←hA.2,rays,card_image_of_injective _ (column_injective A (F.nonsingular A hA.1)),card_univ]
    simp [Dim,DouaiStar.Coord,Fintype.card_sum]
  dual_pair := by
    intro σ hσ a ha b hb
    let A := representative F σ
    have hA := representative_spec F hσ
    have hu : IsUnit A.det := Int.isUnit_iff_natAbs_eq.mpr (hs A hA.1)
    let i := colIndex A a
    let j := colIndex A b
    have ha' : a∈rays A := hA.2.symm ▸ ha
    have hb' : b∈rays A := hA.2.symm ▸ hb
    have hai := colIndex_spec A ha'
    have hbj := colIndex_spec A hb'
    have hprod := congrArg (fun M:ZMat (Dim k)=>M i j) (nonsing_inv_mul A hu)
    change (∑ p,A⁻¹ i p*A p j)=(1:ZMat (Dim k)) i j at hprod
    have he : i=j ↔ a=b := by
      constructor
      · intro h
        exact hai.symm.trans ((congrArg (column A) h).trans hbj)
      · intro h
        exact congrArg (colIndex A) h
    unfold DouaiStar.dotZ dualRow
    change (∑ p,A⁻¹ i p*b p)=_
    have hh : (∑ p,A⁻¹ i p*b p)=∑ p,A⁻¹ i p*A p j := by
      rw [←hbj]
      rfl
    rw [hh,hprod,Matrix.one_apply]
    simp [he]
  reconstruct := by
    intro σ hσ x
    let A := representative F σ
    have hA := representative_spec F hσ
    have hn := F.nonsingular A hA.1
    have hu : IsUnit A.det := Int.isUnit_iff_natAbs_eq.mpr (hs A hA.1)
    rw [←hA.2,combo_matrix A hn]
    have hre : (fun j=>DouaiStar.dotR (dualRow F σ (column A j)) x)=
        castMat A⁻¹ *ᵥ x := by
      ext j
      unfold DouaiStar.dotR dualRow
      change (∑ p,(A⁻¹ (colIndex A (column A j)) p:ℝ)*x p)=_
      rw [colIndex_column A hn]
      rfl
    -- The rewrite of σ also occurs inside dualRow; keep its original argument.
    have hs' : dualRow F (rays A)=dualRow F σ := by rw [hA.2]
    rw [hs',hre,mulVec_mulVec,←castMat_mul,mul_nonsing_inv A hu,castMat_one,one_mulVec]
  complete := by
    intro x
    obtain ⟨A,hA,c,hcn,hce⟩ := F.complete x
    let d : ZVec (Dim k)→ℝ := measure A c
    refine ⟨rays A,mem_image.mpr ⟨A,hA,rfl⟩,d,
      fun r _=>measure_nonneg A c hcn r,?_⟩
    rw [combo_matrix A (F.nonsingular A hA)]
    have he : (fun j=>d (column A j))=c := by
      ext j
      exact measure_column A (F.nonsingular A hA) c j
    rw [he,hce]
  intersection := by
    intro σ hσ τ hτ c d hc hd he r hr hp
    let A := representative F σ
    let B := representative F τ
    have hA := representative_spec F hσ
    have hB := representative_spec F hτ
    have hnA := F.nonsingular A hA.1
    have hnB := F.nonsingular B hB.1
    let a : RVec (Dim k) := fun j=>c (column A j)
    let b : RVec (Dim k) := fun j=>d (column B j)
    have han : ∀ j,0≤a j := fun j=>hc _ (hA.2 ▸ col_mem_rays A j)
    have hbn : ∀ j,0≤b j := fun j=>hd _ (hB.2 ▸ col_mem_rays B j)
    have heq : castMat A *ᵥ a=castMat B *ᵥ b := by
      rw [←combo_matrix A hnA,←combo_matrix B hnB,hA.2,hB.2]
      exact he
    have hh := F.coherent A hA.1 B hB.1 a b han hbn heq r
    have hrA : r∈rays A := hA.2.symm ▸ hr
    obtain ⟨j,_,hj⟩ := mem_image.mp (show r∈univ.image (column A) from hrA)
    have hpos : 0<measure A a r := by
      rw [←hj,measure_column A hnA]
      change 0<c (column A j)
      rw [hj]
      exact hp
    rw [hh] at hpos
    exact hB.2 ▸ measure_positive_ray B b r hpos

/-- Existence of a genuine complete smooth ray-set fan refining any
complete simplicial integral matrix fan, in every dimension ≥2. -/
theorem smooth_refinement_to_star_fan {k:Nat} (F:MatrixFan (Dim k)) :
    ∃ G:MatrixFan (Dim k),∃ hs:∀ A∈G.cones,A.det.natAbs=1,
      Refines G F ∧
      (smoothMatrixFanToFan G hs).maxCones=coneSets G := by
  obtain ⟨G,hs,href⟩ := exists_smooth_refinement F
  exact ⟨G,hs,href,rfl⟩

#print axioms smoothMatrixFanToFan
#print axioms smooth_refinement_to_star_fan
end DouaiStellar


