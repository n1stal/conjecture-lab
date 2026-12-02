module
public import AppendDesc

@[expose] public section
open Finset Polynomial
namespace BrentiHilbert

noncomputable def weightSum (μ:YoungDiagram) (g:ℕ→ℕ→ℚ[X]) : ℚ[X] :=
  ∑ T:Standard μ,g (desc μ T) (lastRow μ T)

def extendWeight (s:Finset (ℕ×ℕ)) (c:ℕ×ℕ) (g:ℕ→ℕ→ℚ[X]) : ℕ→ℕ→ℚ[X] :=
  fun d r=>g (d+(if (s.erase c).card>0∧r<c.1 then 1 else 0)) c.1

noncomputable def weightFuel : ℕ→Finset (ℕ×ℕ)→(ℕ→ℕ→ℚ[X])→ℚ[X]
  | 0,_,g => g 0 0
  | k+1,s,g => if s=∅ then g 0 0 else ∑ c∈maxCells s,weightFuel k (s.erase c) (extendWeight s c g)

theorem weight_empty (μ:YoungDiagram) (h:μ.card=0) (g:ℕ→ℕ→ℚ[X]) :
    weightSum μ g=g 0 0 := by
  unfold weightSum
  have hc:=fcount_empty μ h
  have h0:∀T:Standard μ,desc μ T=0:=by
    intro T
    have hb:=desc_bound_total μ T
    omega
  have h1:∀T:Standard μ,lastRow μ T=0:=by
    intro T
    simp [lastRow,h]
  change Fintype.card (Standard μ)=1 at hc
  simp [h0,h1,hc]

theorem weight_branch (μ:YoungDiagram) (h:0<μ.card) (g:ℕ→ℕ→ℚ[X]) :
    weightSum μ g=∑ c:Corner μ,weightSum (drop μ c) (extendWeight μ.cells c.val.val g) := by
  unfold weightSum
  rw [←Fintype.sum_equiv (branchEquiv μ h) (fun p=>g (desc μ (extendStandard μ p.1 p.2)) (lastRow μ (extendStandard μ p.1 p.2))) _ (by intro p;rfl)]
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro T _
  rw [desc_extend,lastRow_extend]
  rfl

theorem weight_compute (μ:YoungDiagram) (k:ℕ) (hk:μ.card≤k) (g:ℕ→ℕ→ℚ[X]) :
    weightSum μ g=weightFuel k μ.cells g := by
  induction k generalizing μ g with
  | zero =>
    exact weight_empty μ (by omega) g
  | succ k ih =>
    rw [weightFuel]
    by_cases h:μ.cells=∅
    · rw [ite_eq_left h]
      exact weight_empty μ (by simp [h]) g
    · rw [ite_eq_right h]
      have hpos:0<μ.card:=card_pos.mpr (nonempty_iff_ne_empty.mpr h)
      rw [weight_branch μ hpos]
      have he : (∑ c:Corner μ,weightSum (drop μ c) (extendWeight μ.cells c.val.val g))=
          ∑ c:Corner μ,weightFuel k (μ.cells.erase c.val.val) (extendWeight μ.cells c.val.val g) := by
        apply sum_congr rfl
        intro c _
        exact ih (drop μ c) (by rw [drop_card];omega) _
      rw [he]
      let E:=cornerEquiv μ
      calc
        _ = ∑ a:↥(maxCells μ.cells),weightFuel k (μ.cells.erase a.val) (extendWeight μ.cells a.val g) := by
          apply Fintype.sum_equiv E
          intro c
          rfl
        _ = _ := Finset.sum_coe_sort (maxCells μ.cells) (fun a:ℕ×ℕ=>
          weightFuel k (μ.cells.erase a) (extendWeight μ.cells a g))

theorem schur_via_weight (μ:YoungDiagram) :
    schurSpecialization μ=weightFuel μ.card μ.cells (fun d _=>B μ.card (-(d:ℤ))) :=
  by
    change weightSum μ (fun d _=>B μ.card (-(d:ℤ)))=_
    exact weight_compute μ μ.card (le_refl _) _

#print axioms weight_compute
end BrentiHilbert
