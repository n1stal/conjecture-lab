module
public import LatticeCounts
@[expose] public section
open Finset
namespace FerroniIndependence

abbrev Ground (a b c : ℕ) := Fin a ⊕ Fin b ⊕ Fin c
abbrev Aug (a b c : ℕ) := Fin a ⊕ Fin b ⊕ Fin c ⊕ Unit

noncomputable def sumA {a b c : ℕ} (f : Aug a b c→ℕ) : ℕ := ∑ i:Fin a, f (.inl i)
noncomputable def sumB {a b c : ℕ} (f : Aug a b c→ℕ) : ℕ := ∑ i:Fin b, f (.inr (.inl i))
noncomputable def sumC {a b c : ℕ} (f : Aug a b c→ℕ) : ℕ := ∑ i:Fin c, f (.inr (.inr (.inl i)))
noncomputable def good {a b c q : ℕ} (f : Comp (Aug a b c) (2*q)) : Prop :=
  sumA f.val≤q ∧ sumB f.val≤q ∧ sumC f.val≤q

noncomputable def sumGroundA {a b c:ℕ} (f : Ground a b c→ℕ) : ℕ := ∑ i:Fin a,f (.inl i)
noncomputable def sumGroundB {a b c:ℕ} (f : Ground a b c→ℕ) : ℕ := ∑ i:Fin b,f (.inr (.inl i))
noncomputable def sumGroundC {a b c:ℕ} (f : Ground a b c→ℕ) : ℕ := ∑ i:Fin c,f (.inr (.inr i))

/-- Literal integral points in q times the independence polytope of the rank-two
matroid with three parallel classes: nonnegative integral coordinates, every class
sum at most q, total sum at most 2q. -/
def Lattice (a b c q : ℕ) :=
  { f : Ground a b c→ℕ // (∑ i,f i)≤2*q ∧ sumGroundA f≤q ∧ sumGroundB f≤q ∧ sumGroundC f≤q }

def augOption (a b c : ℕ) : Aug a b c ≃ Option (Ground a b c) where
  toFun x := match x with
  | .inl i => some (.inl i)
  | .inr (.inl i) => some (.inr (.inl i))
  | .inr (.inr (.inl i)) => some (.inr (.inr i))
  | .inr (.inr (.inr ())) => none
  invFun x := match x with
  | none => .inr (.inr (.inr ()))
  | some (.inl i) => .inl i
  | some (.inr (.inl i)) => .inr (.inl i)
  | some (.inr (.inr i)) => .inr (.inr (.inl i))
  left_inv := by intro x; rcases x with i|i; rfl; rcases i with j|j; rfl; rcases j with k|k; rfl; cases k; rfl
  right_inv := by intro x; rcases x with _|x; rfl; rcases x with i|i; rfl; rcases i with j|j <;> rfl

noncomputable def latticeEquiv (a b c q : ℕ) :
  {f : Comp (Aug a b c) (2*q) // good f} ≃ Lattice a b c q := by
  let e := (compReindex (augOption a b c) (2*q)).trans (boundCompEquiv (Ground a b c) (2*q)).symm
  let P : Bound (Ground a b c) (2*q) → Prop :=
    fun f => sumGroundA f.val≤q ∧ sumGroundB f.val≤q ∧ sumGroundC f.val≤q
  have h : ∀ f : Comp (Aug a b c) (2*q), good f ↔ P (e f) := by intro f; rfl
  exact (e.subtypeEquiv h).trans {
    toFun := fun f => ⟨f.val.val,f.val.prop,f.prop⟩
    invFun := fun f => ⟨⟨f.val,f.prop.1⟩,f.prop.2⟩
    left_inv := by intro f; rfl
    right_inv := by intro f; rfl }

theorem sum_aug {a b c q:ℕ} (f : Comp (Aug a b c) (2*q)) :
  sumA f.val+sumB f.val+sumC f.val+f.val (.inr (.inr (.inr ())))=2*q := by
  have h := f.prop
  simp only [Fintype.sum_sum_type,Finset.univ_unique,Finset.sum_singleton] at h
  rw [show (default:Unit)=() by rfl] at h
  unfold sumA sumB sumC
  omega

def swapAB (a b c : ℕ) : Aug a b c ≃ Aug b a c where
  toFun x := match x with
    | .inl i => .inr (.inl i)
    | .inr (.inl i) => .inl i
    | .inr (.inr i) => .inr (.inr i)
  invFun x := match x with
    | .inl i => .inr (.inl i)
    | .inr (.inl i) => .inl i
    | .inr (.inr i) => .inr (.inr i)
  left_inv := by intro x; rcases x with i|i; rfl; rcases i with j|j <;> rfl
  right_inv := by intro x; rcases x with i|i; rfl; rcases i with j|j <;> rfl

def swapAC (a b c : ℕ) : Aug a b c ≃ Aug c b a where
  toFun x := match x with
    | .inl i => .inr (.inr (.inl i))
    | .inr (.inl i) => .inr (.inl i)
    | .inr (.inr (.inl i)) => .inl i
    | .inr (.inr (.inr ())) => .inr (.inr (.inr ()))
  invFun x := match x with
    | .inl i => .inr (.inr (.inl i))
    | .inr (.inl i) => .inr (.inl i)
    | .inr (.inr (.inl i)) => .inl i
    | .inr (.inr (.inr ())) => .inr (.inr (.inr ()))
  left_inv := by intro x; rcases x with i|i; rfl; rcases i with j|j; rfl; rcases j with k|k; rfl; cases k; rfl
  right_inv := by intro x; rcases x with i|i; rfl; rcases i with j|j; rfl; rcases j with k|k; rfl; cases k; rfl

noncomputable def V (a m q : ℕ) : ℕ :=
  ∑ k ∈ range a, (q+k).choose k * (q+(m-k-1)-1).choose (m-k-1)

theorem actual_partition (a b c q : ℕ) :
    Nat.card (Comp (Aug a b c) (2*q)) =
    Nat.card (Lattice a b c q) + V a (a+b+c+1) q + V b (a+b+c+1) q + V c (a+b+c+1) q := by
  classical
  let τ := Comp (Aug a b c) (2*q)
  let A : τ→Prop := fun f => q<sumA f.val
  let B : τ→Prop := fun f => q<sumB f.val
  let C : τ→Prop := fun f => q<sumC f.val
  let G : τ→Prop := fun f => good f
  have hDis : ∀ f:τ, ¬(A f ∧ B f) ∧ ¬(A f ∧ C f) ∧ ¬(B f ∧ C f) := by
    intro f
    have h := sum_aug f
    dsimp [A,B,C]
    omega
  have hg : ∀ f:τ, G f ↔ ¬A f ∧ ¬B f ∧ ¬C f := by intro f; simp [G,good,A,B,C]
  let e : τ ≃ ({f // G f} ⊕ ({f // A f} ⊕ ({f // B f} ⊕ {f // C f}))) := {
    toFun := fun f => if a : A f then .inr (.inl ⟨f,a⟩)
      else if b : B f then .inr (.inr (.inl ⟨f,b⟩))
      else if c : C f then .inr (.inr (.inr ⟨f,c⟩))
      else .inl ⟨f,(hg f).2 ⟨a,b,c⟩⟩
    invFun := fun f => f.elim Subtype.val (fun f => f.elim Subtype.val (fun f => f.elim Subtype.val Subtype.val))
    left_inv := by intro f; dsimp; split_ifs <;> rfl
    right_inv := by
      intro x
      rcases x with g|x
      · have h := (hg g.val).1 g.prop
        simp [h.1,h.2.1,h.2.2]
      rcases x with a|x
      · simp [a.prop]
      rcases x with b|c
      · have ha : ¬A b.val := fun h => (hDis b.val).1 ⟨h,b.prop⟩
        simp [ha,b.prop]
      · have ha : ¬A c.val := fun h => (hDis c.val).2.1 ⟨h,c.prop⟩
        have hb : ¬B c.val := fun h => (hDis c.val).2.2 ⟨h,c.prop⟩
        simp [ha,hb,c.prop] }
  have ca : Nat.card {f // A f}=V a (a+b+c+1) q := by
    change badCount (Fin a) (Fin b ⊕ Fin c ⊕ Unit) q = _
    rw [badCount_formula _ _ _ (by simp)]
    simp only [Fintype.card_fin,Fintype.card_sum,Fintype.card_unit]
    unfold V
    apply sum_congr rfl
    intro k hk
    congr 2 <;> omega
  have cb : Nat.card {f // B f}=V b (a+b+c+1) q := by
    have eB : {f // B f} ≃ {f : Comp (Aug b a c) (2*q) // q<sumA f.val} :=
      (compReindex (swapAB a b c) (2*q)).subtypeEquiv (by intro f; rfl)
    rw [Nat.card_congr eB]
    change badCount (Fin b) (Fin a ⊕ Fin c ⊕ Unit) q = _
    rw [badCount_formula _ _ _ (by simp)]
    simp only [Fintype.card_fin,Fintype.card_sum,Fintype.card_unit]
    unfold V
    apply sum_congr rfl
    intro k hk
    congr 2 <;> omega
  have cc : Nat.card {f // C f}=V c (a+b+c+1) q := by
    have eC : {f // C f} ≃ {f : Comp (Aug c b a) (2*q) // q<sumA f.val} :=
      (compReindex (swapAC a b c) (2*q)).subtypeEquiv (by intro f; rfl)
    rw [Nat.card_congr eC]
    change badCount (Fin c) (Fin b ⊕ Fin a ⊕ Unit) q = _
    rw [badCount_formula _ _ _ (by simp)]
    simp only [Fintype.card_fin,Fintype.card_sum,Fintype.card_unit]
    unfold V
    apply sum_congr rfl
    intro k hk
    congr 2 <;> omega
  change Nat.card τ = _
  rw [Nat.card_congr e,Nat.card_sum,Nat.card_sum,Nat.card_sum,ca,cb,cc]
  have cg : Nat.card {f // G f} = Nat.card (Lattice a b c q) := Nat.card_congr (latticeEquiv a b c q)
  rw [cg]
  omega

end FerroniIndependence
