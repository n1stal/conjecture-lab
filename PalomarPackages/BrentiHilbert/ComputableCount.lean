module
public import ShapeFacts

@[expose] public section
open Finset
namespace BrentiHilbert

def maxCells (s : Finset (ℕ×ℕ)) : Finset (ℕ×ℕ) :=
  s.filter (fun a=>∀ b∈s,a≤b→b=a)

def cornerEquiv (μ:YoungDiagram) : Corner μ ≃ ↥(maxCells μ.cells) where
  toFun a := ⟨a.val.val,mem_filter.mpr ⟨a.val.property,fun b hb h=>congrArg
    (fun d:Cell μ=>d.val) (a.property ⟨b,hb⟩ h)⟩⟩
  invFun a := ⟨⟨a.val,(mem_filter.mp a.property).1⟩,by
    intro b hb
    apply Subtype.ext
    exact (mem_filter.mp a.property).2 b.val b.property hb⟩
  left_inv _ := rfl
  right_inv _ := rfl

def countFuel : ℕ→Finset (ℕ×ℕ)→ℕ
  | 0,_ => 1
  | k+1,s => if s=∅ then 1 else ∑ a∈maxCells s,countFuel k (s.erase a)

theorem fcount_empty (μ:YoungDiagram) (h:μ.card=0) : fcount μ=1 := by
  have he : IsEmpty (Cell μ) := Fintype.card_eq_zero_iff.mp (by simpa using h)
  have : Subsingleton (Standard μ) := ⟨fun T S=>by
    apply Subtype.ext
    ext c
    exact (he.false c).elim⟩
  have : Nonempty (Standard μ) := ⟨rowMajor μ⟩
  unfold fcount
  exact Fintype.card_eq_one_iff.mpr ⟨rowMajor μ,fun _=>Subsingleton.elim _ _⟩

theorem fcount_compute (μ:YoungDiagram) (k:ℕ) (hk:μ.card≤k) :
    fcount μ=countFuel k μ.cells := by
  induction k generalizing μ with
  | zero =>
    exact fcount_empty μ (by omega)
  | succ k ih =>
    rw [countFuel]
    by_cases h:μ.cells=∅
    · rw [ite_eq_left h]
      exact fcount_empty μ (by simp [h])
    · rw [ite_eq_right h]
      have hpos:0<μ.card:=card_pos.mpr (nonempty_iff_ne_empty.mpr h)
      rw [fcount_branch μ hpos]
      have he : (∑ c:Corner μ,fcount (drop μ c))=
          ∑ c:Corner μ,countFuel k (μ.cells.erase c.val.val) := by
        apply sum_congr rfl
        intro c _
        exact ih (drop μ c) (by rw [drop_card];omega)
      rw [he]
      let E:=cornerEquiv μ
      calc
        _ = ∑ a:↥(maxCells μ.cells),countFuel k (μ.cells.erase a.val) := by
          apply Fintype.sum_equiv E
          intro c
          rfl
        _ = _ := Finset.sum_coe_sort (maxCells μ.cells) (fun a:ℕ×ℕ=>countFuel k (μ.cells.erase a))

#print axioms fcount_compute
end BrentiHilbert
