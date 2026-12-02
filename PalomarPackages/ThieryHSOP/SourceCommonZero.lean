module

public import StarCancellation
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace ThieryHSOP
open scoped BigOperators

theorem edgeRelabel_valid {V W : Type*} (f : V ≃ W) (e : Edge V) :
    ¬ (e.val.map f).IsDiag :=
  fun h=>e.property ((Sym2.isDiag_map f.injective).mp h)

def edgeRelabelFun {V W : Type*} (f : V ≃ W) (e : Edge V) : Edge W :=
  ⟨e.val.map f, edgeRelabel_valid f e⟩

theorem edgeRelabel_left {V W : Type*} (f : V ≃ W) (e : Edge V) :
    edgeRelabelFun f.symm (edgeRelabelFun f e) = e := by
  apply Subtype.ext
  simp only [edgeRelabelFun,Sym2.map_map,Equiv.symm_comp_self]
  simp

theorem edgeRelabel_right {V W : Type*} (f : V ≃ W) (e : Edge W) :
    edgeRelabelFun f (edgeRelabelFun f.symm e) = e := by
  apply Subtype.ext
  simp only [edgeRelabelFun,Sym2.map_map,Equiv.self_comp_symm]
  simp

def edgeRelabel {V W : Type*} (f : V ≃ W) : Edge V ≃ Edge W where
  toFun := edgeRelabelFun f
  invFun := edgeRelabelFun f.symm
  left_inv := edgeRelabel_left f
  right_inv := edgeRelabel_right f

theorem mem_edgeRelabel {V W : Type*} (f : V ≃ W) (v : V) (e : Edge V) :
    f v ∈ (edgeRelabel f e).val ↔ v ∈ e.val := by
  change f v ∈ e.val.map f ↔ _
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨a,ha,he⟩
    exact f.injective he ▸ ha
  · intro h
    exact ⟨v,h,rfl⟩

theorem edgePower_relabel {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (f : V ≃ W) (x : Edge W→ℂ) (j : ℕ) :
    edgePower (x ∘ edgeRelabel f) j = edgePower x j := by
  unfold edgePower
  exact Fintype.sum_equiv (edgeRelabel f) _ _ (by intro e; rfl)

theorem star_relabel {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (f : V ≃ W) (x : Edge W→ℂ) (v : V) :
    star (x ∘ edgeRelabel f) v = star x (f v) := by
  unfold star
  apply Fintype.sum_equiv (edgeRelabel f)
  intro e
  simp only [Function.comp_apply,mem_edgeRelabel]

theorem proposed_degree_lt {k : ℕ} (hk : 0<k) :
    (12*k).choose 2 < edgeCount k := by
  rw [Nat.choose_two_right]
  have h : (12*k)*(12*k-1) < (12*k)*(12*k+1) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have he : (12*k)*(12*k+1)=2*edgeCount k := by unfold edgeCount orbitCount; ring
  rw [he] at h
  omega

theorem common_zero_all_sizes (k : ℕ) (hk : 0<k) :
    ∃ x : Edge (Fin (12*k+1))→ℂ,
      (∀ e,x e≠0) ∧
      (∀ v,star x v=0) ∧
      (∀ j:ℕ,0<j→j<6*k*(12*k+1)→edgePower x j=0) ∧
      (∀ e,x e^(6*k*(12*k+1))=1) := by
  have hN : 0<edgeCount k := Nat.mul_pos (by decide) (orbitCount_pos hk)
  let ζ := Complex.exp (2*Real.pi*Complex.I/edgeCount k)
  have hζ : IsPrimitiveRoot ζ (edgeCount k) :=
    Complex.isPrimitiveRoot_exp _ (Nat.ne_of_gt hN)
  let f : Fin (12*k+1) ≃ Vert k := (ZMod.finEquiv _).toEquiv
  let x : Edge (Fin (12*k+1))→ℂ := edgeWeight ζ ∘ edgeRelabel f
  refine ⟨x,?_,?_,?_,?_⟩
  · intro e
    exact edgeWeight_nonzero hk hζ _
  · intro v
    rw [show star x v = star (edgeWeight ζ) (f v) from star_relabel f _ _]
    exact star_zero hk hζ _
  · intro j hj hjlt
    rw [show edgePower x j = edgePower (@edgeWeight k ζ) j from edgePower_relabel f _ _]
    exact edgePower_zero hk hζ j hj (by simpa [edgeCount,orbitCount,mul_assoc] using hjlt)
  · intro e
    change (edgeWeight ζ (edgeRelabel f e))^(6*k*(12*k+1))=1
    simpa [edgeCount,orbitCount,mul_assoc] using edgeWeight_pow_edgeCount hζ (edgeRelabel f e)

/-- Literal common-zero formulation of Conjecture 4.2, via the paper's
Characterisation 4.4. The duplicate degree-one parameter is harmless. -/
def CommonZeroConjecture : Prop :=
  ∀ n : ℕ, 3≤n → ∀ x : Edge (Fin n)→ℂ,
    (∀ j:ℕ, 0<j → j≤(n-1).choose 2 → edgePower x j=0) →
    (∀ j:ℕ, 0<j → j≤n → starPower x j=0) →
    ∀ e, x e=0

theorem common_zero_counterexample_family (k : ℕ) (hk : 0<k) :
    ∃ x : Edge (Fin (12*k+1))→ℂ,
      (∀ e,x e≠0) ∧
      (∀ j:ℕ, 0<j → j≤(12*k).choose 2 → edgePower x j=0) ∧
      (∀ j:ℕ, 0<j → j≤12*k+1 → starPower x j=0) := by
  obtain ⟨x,hne,hstar,hp,hroot⟩ := common_zero_all_sizes k hk
  refine ⟨x,hne,?_,?_⟩
  · intro j hj hjle
    exact hp j hj (by
      have h := lt_of_le_of_lt hjle (proposed_degree_lt hk)
      simpa [edgeCount,orbitCount,mul_assoc] using h)
  · intro j hj _
    unfold starPower
    simp [hstar,zero_pow (Nat.ne_of_gt hj)]

theorem thiery_conjecture_4_2_false : ¬ CommonZeroConjecture := by
  intro h
  obtain ⟨x,hne,hp,hs⟩ := common_zero_counterexample_family 1 (by decide)
  have hzero := h 13 (by decide) x (by simpa using hp) hs
  let e : Edge (Fin 13) := ⟨s(0,1), by decide⟩
  exact hne e (hzero e)

#print axioms common_zero_all_sizes
#print axioms common_zero_counterexample_family
#print axioms thiery_conjecture_4_2_false

end ThieryHSOP
