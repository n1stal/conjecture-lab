module
public import FaceTower
@[expose] public section
namespace LWWReal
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

def literalChain (w:Finset E→ℤ)(A:Finset E)(k:ℕ):ℤ :=
  ∑ C:ChainsWithin A k,(-1:ℤ)^(∑ i:Fin k,(C.val i).card)*∏i:Fin k,w (C.val i)

theorem literalChain_zero (w:Finset E→ℤ)(A:Finset E):literalChain w A 0=1 := by
  let C : ChainsWithin A 0 := ⟨fun i=>Fin.elim0 i,⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩⟩
  have h : Subsingleton (ChainsWithin A 0) := ⟨fun x y=>Subtype.ext (funext fun i=>Fin.elim0 i)⟩
  let := h
  unfold literalChain
  rw [Finset.sum_eq_single C]
  · simp
  · intro b _ hn; exact False.elim (hn (Subsingleton.elim _ _))
  · intro hn; exact False.elim (hn (mem_univ _))

theorem literalChain_succ (w:Finset E→ℤ)(A:Finset E)(k:ℕ):
    literalChain w A (k+1) = ∑ B∈A.powerset,(-1:ℤ)^B.card*w B*literalChain w B k := by
  unfold literalChain
  calc
    _ = ∑ p:Σ B:↥A.powerset,ChainsWithin B.val k,
        (-1:ℤ)^(p.1.val.card)*w p.1.val*((-1:ℤ)^(∑ i:Fin k,(p.2.val i).card)*∏ i:Fin k,w (p.2.val i)) := by
      apply Fintype.sum_equiv (chainLastEquiv A k)
      intro C
      change (-1:ℤ)^(∑ i:Fin (k+1),(C.val i).card)*(∏ i:Fin (k+1),w (C.val i)) =
        (-1:ℤ)^((C.val (Fin.last k)).card)*w (C.val (Fin.last k))*((-1:ℤ)^(∑ i:Fin k,(C.val i.castSucc).card)*∏ i:Fin k,w (C.val i.castSucc))
      rw [Fin.sum_univ_castSucc,Fin.prod_univ_castSucc,pow_add]
      ring
    _ = _ := by
      rw [Fintype.sum_sigma]
      simp_rw [←mul_sum]
      change (∑ B ∈ A.powerset.attach,_) = _
      exact sum_attach A.powerset (fun B=> (-1:ℤ)^B.card*w B*∑ C:ChainsWithin B k,(-1:ℤ)^(∑ i:Fin k,(C.val i).card)*∏i:Fin k,w (C.val i))

theorem literalChain_eq (w:Finset E→ℤ)(A:Finset E)(k:ℕ) :
    literalChain w A k=chainEval w A k := by
  induction k generalizing A with
  | zero => rw [literalChain_zero,chainEval]
  | succ k ih =>
    rw [literalChain_succ,chainEval]
    simp_rw [ih]

end
end LWWReal
