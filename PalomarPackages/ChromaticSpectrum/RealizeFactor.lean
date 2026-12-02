module
public import GadgetPolynomial
@[expose] public section
namespace ChromaticSpectrum

def initialSegment (k a : ℕ) : Finset (Fin k) := Finset.univ.filter (fun i=>i.val<a)

@[simp] theorem mem_prefix {k a : ℕ} (i : Fin k) : i∈initialSegment k a ↔ i.val<a := by
  simp [initialSegment]

theorem prefix_subset {k a b : ℕ} (h : a≤b) : initialSegment k a⊆initialSegment k b := by
  intro i hi
  exact (mem_prefix i).mpr (lt_of_lt_of_le ((mem_prefix i).mp hi) h)

theorem prefix_card {k a : ℕ} (h : a≤k) : (initialSegment k a).card=a := by
  let e : Fin a ≃ ↥(initialSegment k a) :=
    { toFun:=fun i=>⟨⟨i.val,lt_of_lt_of_le i.isLt h⟩,(mem_prefix _).mpr i.isLt⟩
      invFun:=fun i=>⟨i.val.val,(mem_prefix _).mp i.property⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl }
  have hc := Nat.card_congr e
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe,Fintype.card_fin] using hc.symm

theorem realize_sizes (k a b j : ℕ) (hab : a≤b) (hja : j≤a) (hk : b+j≤k) :
    ∃ A B : Finset (Fin k), A.card=a ∧ B.card=b ∧ (A∪B).card=b+j := by
  let A := initialSegment k a
  let C := initialSegment k (a-j)
  let U := initialSegment k (b+j)
  let B := C ∪ (U\A)
  have hCA : C⊆A := prefix_subset (by omega)
  have hAU : A⊆U := prefix_subset (by omega)
  have hA : A.card=a := prefix_card (by omega)
  have hC : C.card=a-j := prefix_card (by omega)
  have hU : U.card=b+j := prefix_card hk
  have hdis : Disjoint C (U\A) := by
    rw [Finset.disjoint_left]
    intro u hu hv
    exact (Finset.mem_sdiff.mp hv).2 (hCA hu)
  have hB : B.card=b := by
    rw [show B=C∪(U\A) by rfl,Finset.card_union_of_disjoint hdis,
      Finset.card_sdiff_of_subset hAU,hC,hU,hA]
    omega
  have he : A∪B=U := by
    ext u
    simp only [B,Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro (h|h|⟨h,_⟩)
      · exact hAU h
      · exact hAU (hCA h)
      · exact h
    · intro h
      by_cases hu : u∈A
      · exact Or.inl hu
      · exact Or.inr (Or.inr ⟨h,hu⟩)
  exact ⟨A,B,hA,hB,by rw [he,hU]⟩

theorem realize_pair_value (k a b j d : ℕ) (hab : a≤b) (hja : j≤a) (hk : b+j≤k) :
    ∃ A B : Finset (Fin k), pairValue d A B=(a+d+1)*(b+d)+j := by
  obtain ⟨A,B,hA,hB,hU⟩ := realize_sizes k a b j hab hja hk
  refine ⟨A,B,?_⟩
  rw [pairValue,hA,hB,hU]
  ring

end ChromaticSpectrum
