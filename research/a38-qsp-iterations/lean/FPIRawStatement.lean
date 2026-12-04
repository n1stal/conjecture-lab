module
public import FPISolution
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix

@[expose] public section
namespace A38FPIRegistry
noncomputable section
open Polynomial Matrix Set Filter
open scoped BigOperators Matrix Topology

private def rawHalf (θ:ℝ)(φ:A38FPI.S4):A38.M2 :=
  Nat.rec (motive:=fun _=>A38.M2) (1:A38.M2)
    (fun j H=>A38.Rz (A38.extend φ (j+1))*A38.W θ*H) 3
private theorem rawHalf_eq (θ:ℝ)(φ:A38FPI.S4) : rawHalf θ φ=A38.half 3 θ (A38.extend φ) := by
  rfl
private def rawU (θ:ℝ)(φ:A38FPI.S4):A38.M2 := rawHalf θ φ * A38.Rz (2*A38.extend φ 0) * (rawHalf θ φ)ᵀ
private theorem rawU_eq (θ:ℝ)(φ:A38FPI.S4) : rawU θ φ=A38.qsp 3 θ (A38.extend φ) := by
  simp only [rawU,rawHalf_eq,A38.qsp]

/-- Literal degree-six fixed-point obstruction. The raw symmetric complex
matrix product, response coefficient map, positive inside-root complementary
factor, iterative trajectory, phase periods, and pointwise matrix topology
are independent of candidate proof definitions. -/
theorem palomar_fpi_result :
    ∃ c : Fin 4 → ℝ,
      let Phase := Fin 4 → ℝ
      let M := Matrix (Fin 2) (Fin 2) ℂ
      let Rz : ℝ → M := fun a =>
        !![(Real.cos a : ℂ)+Complex.I*(Real.sin a : ℂ), 0;
           0, (Real.cos a : ℂ)-Complex.I*(Real.sin a : ℂ)]
      let W : ℝ → M := fun θ =>
        !![(Real.cos θ : ℂ), Complex.I*(Real.sin θ : ℂ);
           Complex.I*(Real.sin θ : ℂ), (Real.cos θ : ℂ)]
      let extPhase : Phase → ℕ → ℝ := fun φ j =>
        if h : j < 4 then φ ⟨j,h⟩ else 0
      let V : ℝ → Phase → M := fun θ φ =>
        Nat.rec (motive := fun _ => M) (1 : M)
          (fun j H => Rz (extPhase φ (j+1)) * W θ * H) 3
      let U : ℝ → Phase → M := fun θ φ =>
        V θ φ * Rz (2*extPhase φ 0) * (V θ φ)ᵀ
      let synth : Phase → ℝ → ℝ := fun v θ =>
        ∑ j : Fin 4, v j * Real.cos (2*(j.val : ℝ)*θ)
      let f : ℝ[X] := ∑ j : Fin 4, c j • Polynomial.Chebyshev.T ℝ (2*(j.val : ℤ))
      let zAt : ℝ → ℂ := fun θ => (Real.cos (2*θ):ℂ)+Complex.I*(Real.sin (2*θ):ℂ)
      f.natDegree=6 ∧ (∀ x:ℝ,f.eval (-x)=f.eval x) ∧
      (∃ B:ℝ,B<1 ∧ ∀ x∈Set.Icc (-1:ℝ) 1,|f.eval x|≤B) ∧
      ∃ F : Phase → Phase,
        (∀ φ θ,synth (F φ) θ=(U θ φ 0 0).im) ∧
        (∀ H:Phase→Phase,(∀ φ θ,synth (H φ) θ=(U θ φ 0 0).im)→H=F) ∧
        ∃ φref : Phase, F φref=c ∧
          (∃ A:Polynomial ℂ,A.natDegree=6 ∧ A.leadingCoeff.im=0 ∧ 0<A.leadingCoeff.re ∧
             (∀ n:ℕ,(A.coeff n).im=0) ∧ (∀ z:ℂ,1≤‖z‖→A.eval z≠0) ∧
             (∀ θ:ℝ,A.eval (zAt θ)=(zAt θ)^3*
               (((U θ φref 0 0).re:ℂ)+Complex.I*((U θ φref 0 1).im:ℂ)))) ∧
          ∃ v:ℕ→Phase,v 0=0 ∧ (∀ n,v (n+1)=v n+(1/2:ℝ) • (c-F (v n))) ∧
             ∃ δ:ℝ,0<δ ∧
               (∀ n:ℕ,∀ k:Fin 4→ℤ,δ≤‖v n-(φref+(fun i=>(k i:ℝ)*Real.pi))‖) ∧
               (∀ s:ℕ→ℕ,¬(∀ θ:ℝ,Tendsto (fun n=>U θ (v (s n))) atTop (𝓝 (U θ φref)))) := by
  obtain ⟨α,hα0,hα,hdeg,heven,hbound,hcoeff,hmax,_,_,_,δ,hδ,hsep,hno⟩ :=
    A38FPI.fpi_failure_physical_maximal_degree_six
  refine ⟨A38FPI.target α,hdeg,heven,hbound,A38.coeffMap 3,?_,?_,A38FPI.phaseRef α,hcoeff.symm,?_,
    A38FPI.fpi α,rfl,?_,δ,hδ,?_,?_⟩
  · intro φ θ
    change A38.synth 3 (A38.coeffMap 3 φ) θ=(rawU θ φ 0 0).im
    rw [rawU_eq]
    exact A38.coeffMap_response 3 φ θ
  · intro H hH
    funext φ
    apply A38.synth_injective 3 (H φ) (A38.coeffMap 3 φ)
    intro θ
    have hh:=hH φ θ
    change A38.synth 3 (H φ) θ=(rawU θ φ 0 0).im at hh
    rw [rawU_eq] at hh
    exact hh.trans (A38.coeffMap_response 3 φ θ).symm
  · obtain ⟨A,hD,hI,hR,hC,hZ,hE⟩:=hmax
    refine ⟨A,hD,hI,hR,hC,hZ,?_⟩
    intro θ
    change A.eval (A38FPI.zAt θ)=(A38FPI.zAt θ)^3*
      (((rawU θ (A38FPI.phaseRef α) 0 0).re:ℂ)+Complex.I*((rawU θ (A38FPI.phaseRef α) 0 1).im:ℂ))
    rw [rawU_eq]
    exact hE θ
  · intro n
    rfl
  · exact hsep
  · intro s hs
    apply hno s
    intro θ
    have hh:=hs θ
    change Tendsto (fun n=>rawU θ (A38FPI.fpi α (s n))) atTop (𝓝 (rawU θ (A38FPI.phaseRef α))) at hh
    simpa only [rawU_eq] using hh

#print axioms palomar_fpi_result

end
end A38FPIRegistry
