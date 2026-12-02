module
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.Fin
@[expose] public section
namespace FractionalForest

abbrev Group (b d:ℕ) := Σ j:Fin (d+1), Fin (b^j.val)
abbrev TreeVertex (b d:ℕ) := Group b d × Bool

def parentRel {b d:ℕ} (p c:Group b d):Prop :=
  c.1.val=p.1.val+1 ∧ c.2.val/b=p.2.val

instance {b d:ℕ} (p c:Group b d):Decidable (parentRel p c) :=
  inferInstanceAs (Decidable (c.1.val=p.1.val+1 ∧ c.2.val/b=p.2.val))

def treeGraph (b d:ℕ):SimpleGraph (TreeVertex b d) where
  Adj x y := parentRel x.1 y.1 ∨ parentRel y.1 x.1
  symm := ⟨fun _ _ h=>h.symm⟩
  loopless := ⟨fun x h=>by rcases h with h|h <;> have := h.1 <;> omega⟩

instance (b d:ℕ):DecidableRel (treeGraph b d).Adj :=
  fun x y=>inferInstanceAs (Decidable (parentRel x.1 y.1 ∨ parentRel y.1 x.1))

def treeColor {b d:ℕ}(v:TreeVertex b d):Bool := v.1.1.val%2=0

theorem tree_color_adj {b d:ℕ}{x y:TreeVertex b d}(h:(treeGraph b d).Adj x y) :
    treeColor x≠treeColor y := by
  change parentRel x.1 y.1 ∨ parentRel y.1 x.1 at h
  unfold treeColor
  rcases h with h|h
  all_goals
    have hlev:=h.1
    intro heq
    by_cases hx:x.1.1.val%2=0 <;> by_cases hy:y.1.1.val%2=0 <;> simp_all <;> omega

theorem tree_triangle_free {b d:ℕ} :
    ∀ a b' c:TreeVertex b d,(treeGraph b d).Adj a b'→(treeGraph b d).Adj b' c→¬(treeGraph b d).Adj c a := by
  intro a b' c ha hb hc
  have h1:=tree_color_adj ha
  have h2:=tree_color_adj hb
  have h3:=tree_color_adj hc
  cases haC:treeColor a <;> cases hbC:treeColor b' <;> cases hcC:treeColor c <;> simp_all

def kidsEquiv (b j:ℕ):Fin (b^j)×Fin b ≃ Fin (b^(j+1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ b j).symm)

theorem kidsEquiv_val {b j:ℕ}(i:Fin (b^j))(k:Fin b):
    (kidsEquiv b j (i,k)).val=k.val+b*i.val := rfl

def node {b d:ℕ}(j:Fin (d+1))(i:Fin (b^j.val))(s:Bool):TreeVertex b d := (⟨j,i⟩,s)

theorem child_adj {b d:ℕ}(hb:0<b)(j:Fin d)(i:Fin (b^j.val))(k:Fin b)(s t:Bool):
    (treeGraph b d).Adj (node j.castSucc i s) (node j.succ (kidsEquiv b j.val (i,k)) t) := by
  left
  constructor
  · rfl
  · change (kidsEquiv b j.val (i,k)).val/b=i.val
    rw [kidsEquiv_val,Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt k.isLt,zero_add]

theorem node_bool_ne {b d:ℕ}(j:Fin (d+1))(i:Fin (b^j.val)) :
    node j i false≠node j i true := by simp [node]

end FractionalForest
