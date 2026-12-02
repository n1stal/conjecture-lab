module
public import UnboundedPrefixCount
@[expose] public section
namespace QuantumCover
noncomputable section
open Finset
set_option linter.unusedSectionVars false
lemma gramExp_small_aux (n b l:ℕ) (hb:b≤l) (hn:2*l≤n) :
    gramExp n b+b*(l-b)≤gramExp n l := by
  induction l with
  | zero =>
    have he:b=0:=by omega
    subst b
    simp
  | succ l ih =>
    by_cases h:b=l+1
    · subst b
      simp
    · have hb':b≤l:=by omega
      have hi:=ih hb' (by omega)
      rw [gramExp_succ]
      have hsub:l+1-b=l-b+1:=by omega
      rw [hsub,Nat.mul_add,mul_one]
      omega
variable {E:Type*} [AddCommGroup E] [Module K E] [Module.Finite K E] [Finite E]
theorem gramVectors_small_count (B:LinearMap.BilinForm K E) (hB:B.Nondegenerate)
    {l:ℕ} (G:Fin l→Fin l→K) (hl:2*l≤Module.finrank K E) :
    Nat.card (GramVectors B G)≤2^(l+gramExp (Module.finrank K E) l) := by
  classical
  let J (x:GramVectors B G):Finset (Fin l) := Classical.choose (exists_indexBasis x.val)
  let F : Finset (Fin l)→Type _ := fun J=>ChosenGram B G J
  let f : GramVectors B G→Σ J:Finset (Fin l),F J := fun x=>⟨J x,⟨x,Classical.choose_spec (exists_indexBasis x.val)⟩⟩
  have hi:Function.Injective f:=fun x y h=>congrArg (fun p:Σ J:Finset (Fin l),F J=>p.2.val) h
  have hfib : ∀ J:Finset (Fin l),Nat.card (F J)≤2^(gramExp (Module.finrank K E) l) := by
    intro J
    have hJ:J.card≤l:=by simpa using card_le_univ J
    exact (chosenGram_count B hB G J).trans
      (Nat.pow_le_pow_right (by decide) (gramExp_small_aux _ _ _ hJ hl))
  have hsum:=card_sigma_upper (B:=F) _ hfib
  have hc:=(Nat.card_le_card_of_injective f hi).trans hsum
  rw [Nat.card_eq_fintype_card (α:=Finset (Fin l)),Fintype.card_finset,Fintype.card_fin,←pow_add] at hc
  exact hc
#print axioms gramVectors_small_count
end
end QuantumCover
