module

public import FieldStar

@[expose] public section

namespace ThieryField
open ThieryHSOP
open scoped BigOperators
variable {F : Type*} [hF : Field F]

theorem edgePower_relabel {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (f : V ≃ W) (x : Edge W→F) (j : ℕ) :
    edgePower (x ∘ edgeRelabel f) j = edgePower x j := by
  unfold edgePower
  exact Fintype.sum_equiv (edgeRelabel f) _ _ (by intro e; rfl)

theorem star_relabel {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (f : V ≃ W) (x : Edge W→F) (v : V) :
    star (x ∘ edgeRelabel f) v = star x (f v) := by
  unfold star
  apply Fintype.sum_equiv (edgeRelabel f)
  intro e
  simp only [Function.comp_apply,mem_edgeRelabel]

theorem common_zero_from_primitive (k : ℕ) (hk : 0<k) (ζ : F) (hζ : IsPrimitiveRoot ζ (edgeCount k)) :
    ∃ x : Edge (Fin (12*k+1))→F,
      (∀ e,x e≠0) ∧
      (∀ v,star x v=0) ∧
      (∀ j:ℕ,0<j→j<6*k*(12*k+1)→edgePower x j=0) ∧
      (∀ e,x e^(6*k*(12*k+1))=1) := by
  let f : Fin (12*k+1) ≃ Vert k := (ZMod.finEquiv _).toEquiv
  let x : Edge (Fin (12*k+1))→F := edgeWeight ζ ∘ edgeRelabel f
  refine ⟨x,?_,?_,?_,?_⟩
  · intro e
    exact edgeWeight_nonzero hk hζ _
  · intro v
    rw [show star x v = star (edgeWeight ζ) (f v) from star_relabel f _ _]
    exact star_zero hk hζ _
  · intro j hj hjlt
    rw [show edgePower x j = edgePower (@edgeWeight F hF k ζ) j from edgePower_relabel f _ _]
    exact edgePower_zero hk hζ j hj (by simpa [edgeCount,orbitCount,mul_assoc] using hjlt)
  · intro e
    change (edgeWeight ζ (edgeRelabel f e))^(6*k*(12*k+1))=1
    simpa [edgeCount,orbitCount,mul_assoc] using edgeWeight_pow_edgeCount hζ (edgeRelabel f e)

theorem primitive_of_algebraically_closed [hC : CharZero F] [hA : IsAlgClosed F]
    (m : ℕ) (hm : 0<m) : ∃ ζ:F, IsPrimitiveRoot ζ m := by
  classical
  let : NeZero m := ⟨hm.ne'⟩
  apply card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot.mp
  rw [Nat.card_congr (rootsOfUnityEquivNthRoots F m)]
  let p := (Polynomial.X : Polynomial F)^m - Polynomial.C 1
  have hsep : p.Separable := Polynomial.separable_X_pow_sub_C 1 (by exact_mod_cast hm.ne') one_ne_zero
  have hn : p.natDegree=m := Polynomial.natDegree_X_pow_sub_C 1
  have hp : p≠0 := by intro h; rw [h,Polynomial.natDegree_zero] at hn; omega
  have e : {x:F // x∈Polynomial.nthRoots m (1:F)} ≃ p.rootSet F :=
    Equiv.subtypeEquivRight (fun x=>by
      rw [Polynomial.mem_nthRoots hm,Polynomial.mem_rootSet_of_ne hp]
      simp [p,sub_eq_zero])
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Polynomial.card_rootSet_eq_natDegree hsep (IsAlgClosed.splits_domain _),hn]

theorem common_zero_all_sizes [hC : CharZero F] [hA : IsAlgClosed F]
    (k : ℕ) (hk : 0<k) :
    ∃ x : Edge (Fin (12*k+1))→F,
      (∀ e,x e≠0) ∧
      (∀ v,star x v=0) ∧
      (∀ j:ℕ,0<j→j<6*k*(12*k+1)→edgePower x j=0) ∧
      (∀ e,x e^(6*k*(12*k+1))=1) := by
  obtain ⟨ζ,hζ⟩ := primitive_of_algebraically_closed (F:=F) (edgeCount k) (Nat.mul_pos (by decide) (orbitCount_pos hk))
  exact common_zero_from_primitive k hk ζ hζ

end ThieryField
