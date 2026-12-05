module
public import ESWeakP2Base
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Pi

@[expose] public section
namespace ErdosSos1986.P2
open Finset
open scoped Classical Pointwise BigOperators

variable {n : ℕ}

def Stable (G : SimpleGraph (Fin n)) (x : Bits n) : Prop :=
  ∀ i j, x i=1 → x j=1 → ¬G.Adj i j

noncomputable def indMasks (G : SimpleGraph (Fin n)) : Finset (Bits n) :=
  Finset.univ.filter (Stable G)

@[simp] theorem mem_indMasks {G : SimpleGraph (Fin n)} {x : Bits n} :
    x∈indMasks G ↔ Stable G x := by simp [indMasks]

/-- The measured families consist of actual masks of vertex subsets; an edge must
lie in the ordinary intersection, not merely in the agreement coordinates. -/
def CommonEdge (G : SimpleGraph (Fin n)) (x y : Bits n) : Prop :=
  ∃ i j, G.Adj i j ∧ x i=1 ∧ y i=1 ∧ x j=1 ∧ y j=1

def Weak (G : SimpleGraph (Fin n)) (F : Finset (Bits n)) : Prop :=
  ∀ x∈F, ∀y∈F, x≠y → CommonEdge G x y

theorem commonEdge_of_weak {G : SimpleGraph (Fin n)} {F : Finset (Bits n)}
    (hF : Weak G F) (hcard : 2≤F.card) {x y : Bits n} (hx : x∈F) (hy : y∈F) :
    CommonEdge G x y := by
  by_cases h : x=y
  · subst y
    obtain ⟨z,hz,hne⟩ := Finset.exists_mem_ne hcard x
    obtain ⟨i,j,hij,hi,_,hj,_⟩ := hF x hx z hz hne.symm
    exact ⟨i,j,hij,hi,hi,hj,hj⟩
  · exact hF x hx y hy h

theorem weak_sumset_disjoint {G : SimpleGraph (Fin n)} {F : Finset (Bits n)}
    (hF : Weak G F) (hcard : 2≤F.card) :
    Disjoint (F+indMasks G) (F+{oneMask n}) := by
  classical
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨x,hx,t,ht,hxt⟩ := Finset.mem_add.mp hz
  obtain ⟨y,hy,u,hu,hyu⟩ := Finset.mem_add.mp hz'
  have he : x+t = y+oneMask n := by
    have : u=oneMask n := Finset.mem_singleton.mp hu
    subst u
    exact hxt.trans hyu.symm
  obtain ⟨i,j,hij,hxi,hyi,hxj,hyj⟩ := commonEdge_of_weak hF hcard hx hy
  have atone (k : Fin n) (h₁ : x k=1) (h₂ : y k=1) : t k=1 := by
    have h := congrFun he k
    change x k+t k=y k+1 at h
    rw [h₁,h₂] at h
    exact add_left_cancel h
  exact mem_indMasks.mp ht i j (atone i hxi hyi) (atone j hxj hyj) hij

@[simp] theorem zero_mem_indMasks (G : SimpleGraph (Fin n)) : (0 : Bits n)∈indMasks G := by
  rw [mem_indMasks]; intro i j hi; simp at hi

theorem single_mem_indMasks (G : SimpleGraph (Fin n)) (k : Fin n) :
    Pi.single k (1 : ZMod 2)∈indMasks G := by
  classical
  rw [mem_indMasks]
  intro i j hi hj adj
  by_cases hik : i=k
  · by_cases hjk : j=k
    · subst i; subst j; exact G.loopless.irrefl _ adj
    · simp [Pi.single_eq_of_ne hjk] at hj
  · simp [Pi.single_eq_of_ne hik] at hi

noncomputable def threeInd (G : SimpleGraph (Fin n)) := indMasks G + indMasks G + indMasks G

theorem indMasks_subset_threeInd (G : SimpleGraph (Fin n)) : indMasks G ⊆ threeInd G := by
  intro x hx
  unfold threeInd
  exact Finset.mem_add.mpr ⟨x,Finset.mem_add.mpr ⟨x,hx,0,zero_mem_indMasks G,add_zero _⟩,
    0,zero_mem_indMasks G,add_zero _⟩

theorem closure_bits_of_singles {S : Finset (Bits n)}
    (hs : ∀ i : Fin n, Pi.single i (1 : ZMod 2)∈S) :
    AddSubgroup.closure (S : Set (Bits n))=⊤ := by
  classical
  apply top_unique
  intro x _
  have hx : (∑ i, Pi.single i (x i)) = x := Finset.univ_sum_single x
  rw [←hx]
  apply AddSubgroup.sum_mem
  intro i _
  rcases bit_cases (x i) with h|h
  · rw [h,Pi.single_zero]; exact AddSubgroup.zero_mem _
  · rw [h]; exact AddSubgroup.subset_closure (hs i)

theorem closure_threeInd (G : SimpleGraph (Fin n)) :
    AddSubgroup.closure ((threeInd G : Finset (Bits n)) : Set (Bits n))=⊤ :=
  closure_bits_of_singles fun i => indMasks_subset_threeInd G (single_mem_indMasks G i)

def ColorOn (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (k : ℕ) : Prop :=
  ∃ c : Fin n→ Fin k, ∀ i∈S,∀ j∈S,G.Adj i j → c i≠c j

noncomputable def maskSites (x : Bits n) : Finset (Fin n) := univ.filter (fun i=>x i=1)

@[simp] theorem mem_maskSites {x : Bits n} {i : Fin n} : i∈maskSites x ↔ x i=1 := by
  simp [maskSites]

/-- Actual 3-colouring of selected vertices yields the required triple xor of independent masks. -/
theorem threeColorable_mask_mem {G : SimpleGraph (Fin n)} {x : Bits n}
    (h : ColorOn G (maskSites x) 3) : x∈threeInd G := by
  classical
  obtain ⟨c,hc⟩ := h
  let piece (d : Fin 3) : Bits n := fun i=>if c i=d then x i else 0
  have hs (d : Fin 3) : piece d∈indMasks G := by
    rw [mem_indMasks]
    intro i j hi hj ha
    by_cases hci : c i=d <;> by_cases hcj : c j=d
    · have hxi : x i=1 := by simpa [piece,hci] using hi
      have hxj : x j=1 := by simpa [piece,hcj] using hj
      exact hc i (mem_maskSites.mpr hxi) j (mem_maskSites.mpr hxj) ha (hci.trans hcj.symm)
    all_goals simp_all [piece]
  have hsum : (piece 0+piece 1)+piece 2=x := by
    funext i
    change (piece 0 i +piece 1 i)+piece 2 i=x i
    rcases (show ∀z : Fin 3,z=0 ∨ z=1 ∨ z=2 by decide) (c i) with h|h|h <;> simp [piece,h]
  exact Finset.mem_add.mpr ⟨_,Finset.mem_add.mpr ⟨_,hs 0,_,hs 1,rfl⟩,_,hs 2,hsum⟩

end ErdosSos1986.P2
