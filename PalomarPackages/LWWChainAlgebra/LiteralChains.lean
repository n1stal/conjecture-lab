module
public import HilbertEval
@[expose] public section
namespace LWWAlgebra
open Finset Classical
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {E:Type*} [Fintype E] [DecidableEq E]

abbrev ChainsWithin (A:Finset E)(k:ℕ) := {C:Fin k→Finset E // Monotone C ∧ ∀i,C i⊆A}
instance chainWithinFintype (A:Finset E)(k:ℕ):Fintype (ChainsWithin A k):=Fintype.ofFinite _

def chainLastEquiv (A:Finset E)(k:ℕ) : ChainsWithin A (k+1) ≃ Σ B:↥A.powerset,ChainsWithin B.val k where
  toFun C := ⟨⟨C.val (Fin.last k),mem_powerset.mpr (C.property.2 _)⟩,
    ⟨fun i=>C.val i.castSucc,⟨fun i j hij=>C.property.1 (by simpa using hij),fun i=>C.property.1 (Fin.le_last _)⟩⟩⟩
  invFun p := ⟨Fin.snoc p.2.val p.1.val,by
    refine ⟨?_,?_⟩
    · intro i j hij
      induction j using Fin.lastCases with
      | last =>
        induction i using Fin.lastCases with
        | last => rfl
        | cast i => simpa using p.2.property.2 i
      | cast j =>
        induction i using Fin.lastCases with
        | last => exact False.elim ((not_le_of_gt (Fin.castSucc_lt_last j)) hij)
        | cast i => simpa using p.2.property.1 (show i≤j by simpa using hij)
    · intro i
      induction i using Fin.lastCases with
      | last => simpa using mem_powerset.mp p.1.property
      | cast i =>
        exact (by simpa only [Fin.snoc_castSucc] using (p.2.property.2 i).trans (mem_powerset.mp p.1.property))⟩
  left_inv C := by
    apply Subtype.ext
    exact Fin.snoc_init_self C.val
  right_inv p := by
    rcases p with ⟨B,C⟩
    apply Sigma.ext
    · apply Subtype.ext
      change @Fin.snoc k (fun _=>Finset E) C.val B.val (Fin.last k)=B.val
      exact Fin.snoc_last _ _
    · apply (Subtype.heq_iff_coe_eq (by intro f; simp [Fin.snoc_last])).2
      funext i
      change @Fin.snoc k (fun _=>Finset E) C.val B.val i.castSucc=C.val i
      exact Fin.snoc_castSucc _ _ _

end
end LWWAlgebra
