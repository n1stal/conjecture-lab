module
public import LatticeEquiv
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Polynomial
variable {D:Type*} [Fintype D] [DecidableEq D]

noncomputable def weightedHeight (P:ReflexiveHV D) (G:MatrixFan D) (c:↥(allRays G)→ℕ) : ℕ :=
  ∑ r:↥(allRays G),c r*P.height r.val

theorem weight_le_height (P:ReflexiveHV D) (G:MatrixFan D)
    (c:↥(allRays G)→ℕ) (r:↥(allRays G)) :
    c r≤weightedHeight P G c := by
  have hpos:=P.ray_height_pos G r
  have hh:c r*P.height r.val≤weightedHeight P G c :=
    single_le_sum (f:=fun r=>c r*P.height r.val) (fun _ _=>Nat.zero_le _) (mem_univ _)
  calc
    c r=c r*1 := by simp
    _≤c r*P.height r.val := Nat.mul_le_mul_left _ hpos
    _≤weightedHeight P G c := hh

def FinWeights (G:MatrixFan D) (k:ℕ) := ↥(allRays G)→Fin (k+1)

noncomputable instance (G:MatrixFan D) (k:ℕ) : Fintype (FinWeights G k) := Pi.instFintype

noncomputable def ReflexiveHV.heightCount (P:ReflexiveHV D) (k:ℕ) : ℕ :=
  Nat.card {x:LV D//P.height x=k}

noncomputable def ReflexiveHV.dilateCount (P:ReflexiveHV D) (k:ℕ) : ℕ :=
  Nat.card {x:LV D//P.height x≤k}

theorem ReflexiveHV.heightCount_eq_bounded (P:ReflexiveHV D) (G:MatrixFan D)
    (hG:RefinesGeneral G P.radialFan) (hu:∀ A∈G.cones,A.det.natAbs=1)
    (k:ℕ) : P.heightCount k=
      Nat.card {c:FinWeights G k//Admissible G (fun r=>(c r:ℕ)) ∧
        weightedHeight P G (fun r=>(c r:ℕ))=k} := by
  classical
  let E:=latticeEquiv G hu
  let S := {c:FinWeights G k//Admissible G (fun r=>(c r:ℕ)) ∧
        weightedHeight P G (fun r=>(c r:ℕ))=k}
  let T := {x:LV D//P.height x=k}
  let f:S→T:=fun c=>⟨latticeRep G (fun r=>(c.val r:ℕ)),by
    rw [P.height_latticeRep G hG c.property.1];exact c.property.2⟩
  have hf:Function.Bijective f := by
    constructor
    · intro a b h
      apply Subtype.ext
      funext r
      apply Fin.ext
      have hh := allRayWeight_inj G a.property.1 b.property.1 (congrArg Subtype.val h)
      exact congrFun hh r
    · intro x
      obtain ⟨c,hc,he⟩:=allRayWeight_surj G hu x.val
      have hsum:weightedHeight P G c=k := by
        unfold weightedHeight
        rw [←P.height_latticeRep G hG hc,he,x.property]
      let d:FinWeights G k:=fun r=>⟨c r,by have h:=weight_le_height P G c r;rw [hsum] at h;omega⟩
      have hd:(fun r=>(d r:ℕ))=c:=rfl
      have hs:d∈{d:FinWeights G k|Admissible G (fun r=>(d r:ℕ)) ∧
          weightedHeight P G (fun r=>(d r:ℕ))=k} := by
        change Admissible G (fun r=>(d r:ℕ)) ∧ weightedHeight P G (fun r=>(d r:ℕ))=k
        rw [hd]
        exact ⟨hc,hsum⟩
      exact ⟨⟨d,hs⟩,Subtype.ext he⟩
  exact Nat.card_congr (Equiv.ofBijective f hf).symm

theorem ReflexiveHV.heightCount_eq_bounded_of_le (P:ReflexiveHV D) (G:MatrixFan D)
    (hG:RefinesGeneral G P.radialFan) (hu:∀ A∈G.cones,A.det.natAbs=1)
    (k j:ℕ) (hj:j≤k) : P.heightCount j=
      Nat.card {c:FinWeights G k//Admissible G (fun r=>(c r:ℕ)) ∧
        weightedHeight P G (fun r=>(c r:ℕ))=j} := by
  classical
  let S := {c:FinWeights G k//Admissible G (fun r=>(c r:ℕ)) ∧
        weightedHeight P G (fun r=>(c r:ℕ))=j}
  let T := {x:LV D//P.height x=j}
  let f:S→T:=fun c=>⟨latticeRep G (fun r=>(c.val r:ℕ)),by
    rw [P.height_latticeRep G hG c.property.1];exact c.property.2⟩
  have hf:Function.Bijective f := by
    constructor
    · intro a b h
      apply Subtype.ext
      funext r
      apply Fin.ext
      have hh := allRayWeight_inj G a.property.1 b.property.1 (congrArg Subtype.val h)
      exact congrFun hh r
    · intro x
      obtain ⟨c,hc,he⟩:=allRayWeight_surj G hu x.val
      have hsum:weightedHeight P G c=j := by
        unfold weightedHeight
        rw [←P.height_latticeRep G hG hc,he,x.property]
      let d:FinWeights G k:=fun r=>⟨c r,by have h:=weight_le_height P G c r;rw [hsum] at h;omega⟩
      have hd:(fun r=>(d r:ℕ))=c:=rfl
      have hs:d∈{d:FinWeights G k|Admissible G (fun r=>(d r:ℕ)) ∧
          weightedHeight P G (fun r=>(d r:ℕ))=j} := by
        change Admissible G (fun r=>(d r:ℕ)) ∧ weightedHeight P G (fun r=>(d r:ℕ))=j
        rw [hd]
        exact ⟨hc,hsum⟩
      exact ⟨⟨d,hs⟩,Subtype.ext he⟩
  exact Nat.card_congr (Equiv.ofBijective f hf).symm

theorem ReflexiveHV.dilateCount_eq_bounded (P:ReflexiveHV D) (G:MatrixFan D)
    (hG:RefinesGeneral G P.radialFan) (hu:∀ A∈G.cones,A.det.natAbs=1)
    (k:ℕ) : P.dilateCount k=
      Nat.card {c:FinWeights G k//Admissible G (fun r=>(c r:ℕ)) ∧
        weightedHeight P G (fun r=>(c r:ℕ))≤k} := by
  classical
  let S := {c:FinWeights G k//Admissible G (fun r=>(c r:ℕ)) ∧
        weightedHeight P G (fun r=>(c r:ℕ))≤k}
  let T := {x:LV D//P.height x≤k}
  let f:S→T:=fun c=>⟨latticeRep G (fun r=>(c.val r:ℕ)),by
    rw [P.height_latticeRep G hG c.property.1];exact c.property.2⟩
  have hf:Function.Bijective f := by
    constructor
    · intro a b h
      apply Subtype.ext
      funext r
      apply Fin.ext
      have hh := allRayWeight_inj G a.property.1 b.property.1 (congrArg Subtype.val h)
      exact congrFun hh r
    · intro x
      obtain ⟨c,hc,he⟩:=allRayWeight_surj G hu x.val
      have hsum:weightedHeight P G c≤k := by
        unfold weightedHeight
        rw [←P.height_latticeRep G hG hc,he]
        exact x.property
      let d:FinWeights G k:=fun r=>⟨c r,by have h:=weight_le_height P G c r;omega⟩
      have hd:(fun r=>(d r:ℕ))=c:=rfl
      have hs:d∈{d:FinWeights G k|Admissible G (fun r=>(d r:ℕ)) ∧
          weightedHeight P G (fun r=>(d r:ℕ))≤k} := by
        change Admissible G (fun r=>(d r:ℕ)) ∧ weightedHeight P G (fun r=>(d r:ℕ))≤k
        rw [hd]
        exact ⟨hc,hsum⟩
      exact ⟨⟨d,hs⟩,Subtype.ext he⟩
  exact Nat.card_congr (Equiv.ofBijective f hf).symm

#print axioms ReflexiveHV.heightCount_eq_bounded
#print axioms ReflexiveHV.dilateCount_eq_bounded
end DouaiBarycentric


