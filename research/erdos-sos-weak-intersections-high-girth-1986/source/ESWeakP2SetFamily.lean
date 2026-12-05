module
public import ESWeakP2GraphBridge

@[expose] public section
namespace ErdosSos1986.P2
open Finset
open scoped Classical

/-- Indicator function of an ordinary subset of the graph's vertices. -/
def bitsOfSet {n : ℕ} (T : Finset (Fin n)) : Bits n := fun i=>if i∈T then 1 else 0

@[simp] theorem bitsOfSet_eq_one {n : ℕ} {T : Finset (Fin n)} {i : Fin n} :
    bitsOfSet T i=1 ↔ i∈T := by by_cases h : i∈T <;> simp [bitsOfSet,h]

@[simp] theorem maskSites_bitsOfSet {n : ℕ} (T : Finset (Fin n)) :
    maskSites (bitsOfSet T)=T := by ext i; simp

@[simp] theorem bitsOfSet_maskSites {n : ℕ} (x : Bits n) : bitsOfSet (maskSites x)=x := by
  funext i; rcases bit_cases (x i) with h|h <;> simp [bitsOfSet,h]

noncomputable def setBitsEquiv (n : ℕ) : Finset (Fin n) ≃ Bits n where
  toFun := bitsOfSet
  invFun := maskSites
  left_inv := maskSites_bitsOfSet
  right_inv := bitsOfSet_maskSites

/-- Original distinct-pair (ordinary intersection) definition with finite vertex sets. -/
def WeakSetFamily {n : ℕ} (G : SimpleGraph (Fin n)) (F : Finset (Finset (Fin n))) : Prop :=
  ∀s∈F,∀t∈F,s≠t→∃ i∈s∩t,∃j∈s∩t,G.Adj i j

theorem weak_iff_weakSetFamily {n : ℕ} {G : SimpleGraph (Fin n)} {F : Finset (Finset (Fin n))} :
    Weak G (F.map (setBitsEquiv n).toEmbedding) ↔ WeakSetFamily G F := by
  classical
  constructor
  · intro h s hs t ht hne
    obtain ⟨i,j,hij,his,hit,hjs,hjt⟩ := h (bitsOfSet s) (Finset.mem_map.mpr ⟨s,hs,rfl⟩)
      (bitsOfSet t) (Finset.mem_map.mpr ⟨t,ht,rfl⟩) ((setBitsEquiv n).injective.ne hne)
    exact ⟨i,mem_inter.mpr ⟨bitsOfSet_eq_one.mp his,bitsOfSet_eq_one.mp hit⟩,
           j,mem_inter.mpr ⟨bitsOfSet_eq_one.mp hjs,bitsOfSet_eq_one.mp hjt⟩,hij⟩
  · intro h x hx y hy hxy
    obtain ⟨s,hs,rfl⟩ := mem_map.mp hx
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hy
    have hne : s≠t := by intro e; subst t; exact hxy rfl
    obtain ⟨i,hi,j,hj,hij⟩:=h s hs t ht hne
    exact ⟨i,j,hij,bitsOfSet_eq_one.mpr (mem_inter.mp hi).1,bitsOfSet_eq_one.mpr (mem_inter.mp hi).2,
      bitsOfSet_eq_one.mpr (mem_inter.mp hj).1,bitsOfSet_eq_one.mpr (mem_inter.mp hj).2⟩

end ErdosSos1986.P2
