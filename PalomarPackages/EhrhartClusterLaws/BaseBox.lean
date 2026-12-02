module
public import GroupVertices
@[expose] public section
open Set Finset MeasureTheory EhrhartCluster
open scoped Pointwise
namespace BraunQuestion
variable {I R:Type*} [Fintype I] [Fintype R]
theorem base_in_box (b:I→R→ℤ)(m:ℕ)(L U:R→ℤ)
    (h:∀i j,L j≤(m:ℤ)*b i j ∧ (m:ℤ)*b i j≤U j)
    (a:↥(baseIndices b m)) (j:R):a.val j ∈ Finset.Icc (L j) (U j) := by
  have H: zcast a.val ∈ convexHull ℝ (Set.range fun i=> (m:ℝ) • zcast (b i)) := by
    simpa only [baseIndices,Set.Finite.mem_toFinset,Set.mem_preimage] using a.property
  have V: convexHull ℝ (Set.range fun i=> (m:ℝ) • zcast (b i)) ⊆
      Set.Icc (zcast L) (zcast U) := by
    apply convexHull_min _ (convex_Icc _ _)
    rintro _ ⟨i,rfl⟩
    constructor <;> intro j
    · change (L j:ℝ)≤(m:ℝ)*(b i j:ℝ)
      exact_mod_cast (h i j).1
    · change (m:ℝ)*(b i j:ℝ)≤(U j:ℝ)
      exact_mod_cast (h i j).2
  have hl:((L j:ℤ):ℝ)≤(a.val j:ℝ):=(V H).1 j
  have hu:(a.val j:ℝ)≤(U j:ℝ):=(V H).2 j
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩
theorem base_box_card (b:I→R→ℤ)(m:ℕ)(L U:R→ℤ)
    (h:∀i j,L j≤(m:ℤ)*b i j ∧ (m:ℤ)*b i j≤U j):
    (baseIndices b m).card ≤ ∏j:R,(Finset.Icc (L j) (U j)).card := by
  classical
  let f : ↥(baseIndices b m)→(∀j:R,↥(Finset.Icc (L j) (U j))) :=
    fun a j=>⟨a.val j,base_in_box b m L U h a j⟩
  have hf:Function.Injective f:=by
    intro a d he
    exact Subtype.ext (funext fun j=>congrArg Subtype.val (congrFun he j))
  simpa only [Fintype.card_coe,Fintype.card_pi] using Fintype.card_le_of_injective f hf
#print axioms base_box_card
end BraunQuestion
