module
public import FamilyModel
public import Cycle
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section
namespace FractionalForest
open Finset BigOperators SimpleGraph

variable {b d:ℕ}

def present (S:Finset (TreeVertex b d))(j:Fin (d+1))(i:Fin (b^j.val))(s:Bool):ℕ :=
  if node j i s∈S then 1 else 0

def bothAt (S:Finset (TreeVertex b d))(j:Fin (d+1))(i:Fin (b^j.val)):ℕ :=
  if node j i false∈S ∧ node j i true∈S then 1 else 0

def noneAt (S:Finset (TreeVertex b d))(j:Fin (d+1))(i:Fin (b^j.val)):ℕ :=
  if node j i false∉S ∧ node j i true∉S then 1 else 0

def levelSelected (S:Finset (TreeVertex b d))(j:Fin (d+1)):ℕ :=
  ∑ i:Fin (b^j.val),(present S j i false+present S j i true)

def levelBoth (S:Finset (TreeVertex b d))(j:Fin (d+1)):ℕ :=
  ∑ i:Fin (b^j.val),bothAt S j i

def levelNone (S:Finset (TreeVertex b d))(j:Fin (d+1)):ℕ :=
  ∑ i:Fin (b^j.val),noneAt S j i

theorem level_identity (S:Finset (TreeVertex b d))(j:Fin (d+1)):
    levelSelected S j+levelNone S j = b^j.val+levelBoth S j := by
  unfold levelSelected levelNone levelBoth
  rw [←Finset.sum_add_distrib]
  calc
    _ = ∑ i:Fin (b^j.val), (1+bothAt S j i) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h0:node j i false∈S <;> by_cases h1:node j i true∈S <;>
        simp [present,bothAt,noneAt,h0,h1]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

theorem level_both_le (S:Finset (TreeVertex b d))(j:Fin (d+1)):
    levelBoth S j≤b^j.val := by
  unfold levelBoth
  calc
    _≤∑ _i:Fin (b^j.val),1 := by
      apply Finset.sum_le_sum
      intro i _
      unfold bothAt
      split <;> omega
    _=b^j.val := by simp

theorem child_vertices_ne (j:Fin d)(i:Fin (b^j.val)) {k l:Fin b}
    (hkl:k≠l)(s t:Bool):
    node j.succ (kidsEquiv b j.val (i,k)) s ≠ node j.succ (kidsEquiv b j.val (i,l)) t := by
  intro h
  have h' : kidsEquiv b j.val (i,k)=kidsEquiv b j.val (i,l) := by
    have hh := congrArg (fun v:TreeVertex b d=>v.1) h
    exact eq_of_heq (Sigma.mk.inj_iff.mp hh).2
  exact hkl (congrArg Prod.snd ((kidsEquiv b j.val).injective h'))

theorem child_nonempty_le_one (hb:0<b)(S:Finset (TreeVertex b d))
    (hs:((treeGraph b d).induce (S:Set (TreeVertex b d))).IsAcyclic)
    (j:Fin d)(i:Fin (b^j.val))
    (ha:node j.castSucc i false∈S)(hc:node j.castSucc i true∈S):
    (Finset.univ.filter (fun k:Fin b=>∃s:Bool,node j.succ (kidsEquiv b j.val (i,k)) s∈S)).card≤1 := by
  apply Finset.card_le_one.mpr
  intro k hk l hl
  obtain ⟨s,hs'⟩ := (Finset.mem_filter.mp hk).2
  obtain ⟨t,ht'⟩ := (Finset.mem_filter.mp hl).2
  by_contra hkl
  exact induced_no_four hs ha hs' hc ht'
    (child_adj hb j i k false s) (child_adj hb j i k true s).symm
    (child_adj hb j i l false t) (child_adj hb j i l true t).symm
    (node_bool_ne j.castSucc i) (child_vertices_ne j i hkl s t)

theorem child_none_sum (hb:0<b)(S:Finset (TreeVertex b d))
    (hs:((treeGraph b d).induce (S:Set (TreeVertex b d))).IsAcyclic)
    (j:Fin d)(i:Fin (b^j.val)):
    (b-1)*bothAt S j.castSucc i≤∑ k:Fin b,noneAt S j.succ (kidsEquiv b j.val (i,k)) := by
  unfold bothAt
  split
  · rename_i h
    rw [Nat.mul_one]
    let T : Finset (Fin b) := Finset.univ.filter (fun k:Fin b=>∃s:Bool,node j.succ (kidsEquiv b j.val (i,k)) s∈S)
    have hT:T.card≤1 := child_nonempty_le_one hb S hs j i h.1 h.2
    have heq : (∑ k:Fin b,noneAt S j.succ (kidsEquiv b j.val (i,k)))+T.card=b := by
      have hcard : T.card=∑ k:Fin b,if k∈T then 1 else 0 := by simp
      rw [hcard,←Finset.sum_add_distrib]
      calc
        _=∑ _k:Fin b,1 := by
          apply Finset.sum_congr rfl
          intro k _
          by_cases h0:node j.succ (kidsEquiv b j.val (i,k)) false∈S <;>
            by_cases h1:node j.succ (kidsEquiv b j.val (i,k)) true∈S <;>
            simp [noneAt,T,Bool.exists_bool,h0,h1]
        _=b := by simp
    omega
  · simp

theorem level_none_lower (hb:0<b)(S:Finset (TreeVertex b d))
    (hs:((treeGraph b d).induce (S:Set (TreeVertex b d))).IsAcyclic)(j:Fin d):
    (b-1)*levelBoth S j.castSucc≤levelNone S j.succ := by
  unfold levelBoth levelNone
  rw [Finset.mul_sum]
  have heq : (∑ p:Fin (b^j.val)×Fin b,noneAt S j.succ (kidsEquiv b j.val p)) = ∑ i:Fin (b^j.succ.val),noneAt S j.succ i := (kidsEquiv b j.val).sum_comp _
  rw [←heq]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum (fun i _=>child_none_sum hb S hs j i)

end FractionalForest
