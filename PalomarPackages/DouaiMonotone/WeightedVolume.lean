module
public import SimplexVolume

@[expose] public section


namespace DouaiBarycentric
open DouaiSharp MeasureTheory Set ENNReal Finset Matrix

def WeightedSimplex {n:ℕ} (b:Fin n→ℝ) : Set (Fin n→ℝ) :=
  {x|(∀ i,0≤x i) ∧ ∑ i,b i*x i≤1}

theorem weightedSimplex_volume {n:ℕ} (b:Fin n→ℝ) (hb:∀ i,0<b i) :
    volume (WeightedSimplex b)=ENNReal.ofReal ((∏ i,(b i)⁻¹)/n.factorial) := by
  let A:Matrix (Fin n) (Fin n) ℝ:=diagonal (fun i=>(b i)⁻¹)
  let f: (Fin n→ℝ)→ₗ[ℝ](Fin n→ℝ):=A.toLin'
  have hf:∀ x:Fin n→ℝ,∀ i:Fin n,f x i=(b i)⁻¹*x i := by
    intro x i
    change (A *ᵥ x) i=_
    simp [A,mulVec_diagonal]
  have he:WeightedSimplex b=f '' PosSimplex n 1 := by
    ext x
    constructor
    · intro hx
      let y:Fin n→ℝ:=fun i=>b i*x i
      refine ⟨y,⟨fun i=>mul_nonneg (hb i).le (hx.1 i),hx.2⟩,?_⟩
      ext i
      rw [hf]
      dsimp [y]
      rw [←mul_assoc,inv_mul_cancel₀ (hb i).ne',one_mul]
    · rintro ⟨y,hy,rfl⟩
      constructor
      · intro i
        rw [hf]
        exact mul_nonneg (inv_nonneg.mpr (hb i).le) (hy.1 i)
      · have hh:∑ i,b i*f y i=∑ i,y i := by
          apply sum_congr rfl
          intro i _
          rw [hf,←mul_assoc,mul_inv_cancel₀ (hb i).ne',one_mul]
        rw [hh]
        exact hy.2
  rw [he,Measure.addHaar_image_linearMap,posSimplex_volume,←LinearMap.det_toMatrix']
  dsimp only [f]
  rw [LinearMap.toMatrix'_toLin',det_diagonal]
  have hnon:0≤∏ i:Fin n,(b i)⁻¹:=prod_nonneg (fun i _=>inv_nonneg.mpr (hb i).le)
  rw [abs_of_nonneg hnon,←ENNReal.ofReal_mul hnon]
  congr 1
  ring

#print axioms weightedSimplex_volume
end DouaiBarycentric


