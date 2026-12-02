module
public import ClarkePositive
public import ClarkePolytope
public import VeroneseActual
public import VeroneseAll
public import Mathlib.LinearAlgebra.Dimension.RankNullity
@[expose] public section
namespace ClarkeDilates
open scoped BigOperators
open PowerSeries
noncomputable section

def exampleVertices : Finset (Fin 7→ℤ) := Finset.univ.image (rays ℤ)

theorem rays_injective : Function.Injective (rays ℤ) := by decide

def vertexEquiv : Fin 8 ≃ ↥exampleVertices :=
  Equiv.ofBijective (fun i=>⟨rays ℤ i,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩)
    ⟨fun _ _ h=>rays_injective (congrArg Subtype.val h),
      fun v=>by obtain ⟨i,_,hi⟩:=Finset.mem_image.mp v.property; exact ⟨i,Subtype.ext hi⟩⟩

theorem rays_cast (i:Fin 8)(j:Fin 7):((rays ℤ i j:ℤ):ℝ)=rays ℝ i j := by
  fin_cases i <;> fin_cases j <;> norm_num [rays]

theorem exampleCone_eq (z:Fin 7→ℤ):
    actualCone exampleVertices z ↔ cone (fun j=>(z j:ℝ)) := by
  constructor
  · rintro ⟨a,ha,hz⟩
    refine ⟨fun i=>a (vertexEquiv i),fun i=>ha _,?_⟩
    intro j
    dsimp only at hz ⊢
    rw [hz j]
    apply Fintype.sum_equiv vertexEquiv.symm
    intro v
    rw [vertexEquiv.apply_symm_apply]
    have hh : (rays ℤ (vertexEquiv.symm v)) j=v.val j := by
      exact congrArg (fun p:↥exampleVertices=>p.val j) (vertexEquiv.apply_symm_apply v)
    rw [←rays_cast,hh]
  · rintro ⟨a,ha,hz⟩
    refine ⟨fun v=>a (vertexEquiv.symm v),fun v=>ha _,?_⟩
    intro j
    dsimp only at hz ⊢
    rw [hz j]
    apply Fintype.sum_equiv vertexEquiv
    intro i
    rw [vertexEquiv.symm_apply_apply]
    change a i*rays ℝ i j=a i*((rays ℤ i j:ℤ):ℝ)
    rw [rays_cast]

def swapIndex : Fin 7→Fin 7 := ![3,4,5,0,1,2,6]

def exampleSigma : Matrix (Fin 7) (Fin 7) ℤ := fun i j=>if swapIndex i=j then 1 else 0

theorem exampleSigma_action (z:Fin 7→ℤ):
    exampleSigma.mulVec z=coordSwap z := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,exampleSigma,swapIndex,coordSwap,Fin.sum_univ_succ]

theorem actualPoints_eq (k:ℕ):
    Nat.card (pointsAt exampleVertices 6 k)=fullCount k := by
  let e : pointsAt exampleVertices 6 k ≃ {z:latticeCone // z.val 6=(k:ℤ)} :=
   {toFun:=fun z=>⟨⟨z.val,(exampleCone_eq z.val).mp z.property.1⟩,z.property.2⟩,
    invFun:=fun z=>⟨z.val.val,(exampleCone_eq z.val.val).mpr z.val.property,z.property⟩,
    left_inv:=fun _=>rfl,
    right_inv:=fun _=>rfl}
  exact Nat.card_congr e

theorem coordSwap_fixed_iff (z:Fin 7→ℤ):
    coordSwap z=z ↔ z 0=z 3 ∧ z 1=z 4 ∧ z 2=z 5 := by
  constructor
  · intro h
    exact ⟨(congrFun h 0).symm,(congrFun h 1).symm,(congrFun h 2).symm⟩
  · rintro ⟨h0,h1,h2⟩
    funext i
    fin_cases i <;> simp [coordSwap,h0,h1,h2]

theorem actualFixedPoints_eq (k:ℕ):
    Nat.card (fixedAt exampleVertices 6 exampleSigma k)=actualFixedCount k := by
  let e : fixedAt exampleVertices 6 exampleSigma k ≃
      {z:latticeCone // z.val 6=(k:ℤ) ∧ z.val 0=z.val 3 ∧ z.val 1=z.val 4 ∧ z.val 2=z.val 5} :=
    { toFun:=fun z=>⟨⟨z.val.val,(exampleCone_eq z.val.val).mp z.val.property.1⟩,
        z.val.property.2, (coordSwap_fixed_iff z.val.val).mp ((exampleSigma_action z.val.val).symm.trans z.property)⟩,
      invFun:=fun z=>⟨⟨z.val.val,(exampleCone_eq z.val.val).mpr z.val.property,z.property.1⟩,
        (exampleSigma_action z.val.val).trans ((coordSwap_fixed_iff z.val.val).mpr z.property.2)⟩,
      left_inv:=fun _=>rfl,
      right_inv:=fun _=>rfl }
  exact Nat.card_congr e

end
end ClarkeDilates
