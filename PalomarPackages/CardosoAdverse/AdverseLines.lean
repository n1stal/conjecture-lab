module
public import AdverseCore
@[expose] public section
namespace Cardoso
noncomputable section
open Finset
variable {q : ℕ} [NeZero q]
set_option linter.unusedSectionVars false

def lineEquiv (a b : Fin 3) (hab : a≠b) : Cell q ≃ Cell q :=
  Equiv.ofBijective (fun u => (line a u,line b u))
    (Finite.injective_iff_bijective.mp (fun _ _ h =>
      line_pair_inj hab (congrArg Prod.fst h) (congrArg Prod.snd h)))

@[simp] theorem lineEquiv_apply (a b : Fin 3) (hab : a≠b) (u : Cell q) :
    lineEquiv a b hab u = (line a u,line b u) := rfl

theorem line_const (a : Fin 3) (s : ZMod q) :
    lineSum (fun _ : Cell q => (1:ℝ)) a s = q := by
  obtain ⟨b,hb⟩ : ∃ b : Fin 3, a≠b := by
    fin_cases a
    · exact ⟨1,by decide⟩
    · exact ⟨0,by decide⟩
    · exact ⟨0,by decide⟩
  let e := lineEquiv (q:=q) a b hb
  have h := e.sum_comp (fun v : Cell q => if v.1=s then (1:ℝ) else 0)
  change lineSum (fun _ : Cell q => (1:ℝ)) a s = _
  unfold lineSum
  rw [← show (∑ u : Cell q, if line a u = s then (1:ℝ) else 0) =
      ∑ u : Cell q, if (e u).1=s then (1:ℝ) else 0 by rfl] at h
  rw [h, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp [ZMod.card]

def lineIndicator (b : Fin 3) (v : Cell q) (u : Cell q) : ℝ :=
  if line b u=line b v then 1 else 0

def delta (v u : Cell q) : ℝ := if u=v then 1 else 0

theorem line_delta (v : Cell q) (a : Fin 3) (s : ZMod q) :
    lineSum (delta v) a s = if s=line a v then 1 else 0 := by
  unfold lineSum delta
  classical
  calc
    _ = ∑ u : Cell q, if u=v then (if line a v=s then (1:ℝ) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases h:u=v <;> simp [h]
    _ = _ := by simp [eq_comm]

theorem line_indicator_same (a : Fin 3) (v : Cell q) (s : ZMod q) :
    lineSum (lineIndicator a v) a s = if s=line a v then (q:ℝ) else 0 := by
  by_cases h : s=line a v
  · simp only [h,ite_true]
    rw [← line_const a (line a v)]
    unfold lineSum lineIndicator
    apply Finset.sum_congr rfl
    intro u _
    split <;> simp_all
  · simp only [h,ite_false]
    unfold lineSum lineIndicator
    apply Finset.sum_eq_zero
    intro u _
    by_cases hu : line a u=s
    · simp [hu,h]
    · simp [hu]

theorem line_indicator_diff (a b : Fin 3) (hab:a≠b) (v : Cell q) (s : ZMod q) :
    lineSum (lineIndicator b v) a s = 1 := by
  let e := lineEquiv (q:=q) a b hab
  have h := e.sum_comp (fun z : Cell q => if z.1=s then (if z.2=line b v then (1:ℝ) else 0) else 0)
  change lineSum (lineIndicator b v) a s = _
  unfold lineSum lineIndicator
  change (∑ u : Cell q, if (e u).1=s then (if (e u).2=line b v then (1:ℝ) else 0) else 0)=1
  rw [h,Fintype.sum_prod_type]
  simp [Finset.sum_ite_irrel]

theorem line_add (x y : Cell q→ℝ) (a : Fin 3) (s : ZMod q) :
    lineSum (fun u => x u+y u) a s = lineSum x a s+lineSum y a s := by
  unfold lineSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  split <;> simp_all

theorem line_sub (x y : Cell q→ℝ) (a : Fin 3) (s : ZMod q) :
    lineSum (fun u => x u-y u) a s = lineSum x a s-lineSum y a s := by
  unfold lineSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u _
  split <;> simp_all

theorem line_mul (c : ℝ) (x : Cell q→ℝ) (a : Fin 3) (s : ZMod q) :
    lineSum (fun u => c*x u) a s = c*lineSum x a s := by
  unfold lineSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  split <;> simp_all

theorem sum_line (x : Cell q→ℝ) (a : Fin 3) :
    ∑ s : ZMod q, lineSum x a s = ∑ u, x u := by
  unfold lineSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  simp

theorem objective_squares (x : Cell q→ℝ) :
    objective (latin q) 3 x =
      (q:ℝ) - (∑ a : Fin 3, ∑ s : ZMod q, (lineSum x a s - 1)^2)/3 := by
  have hs := incidence_square x
  have h₁ : (∑ a : Fin 3,∑ s : ZMod q, lineSum x a s)=3*(∑ u,x u) := by
    simp_rw [sum_line]
    simp
  have h₂ : (∑ _a : Fin 3, ∑ _s : ZMod q, (1:ℝ))=3*q := by simp [ZMod.card]
  have h₃ : (∑ a : Fin 3,∑ s : ZMod q,(lineSum x a s-1)^2) =
      (∑ a : Fin 3,∑ s : ZMod q,(lineSum x a s)^2) -
      2*(∑ a : Fin 3,∑ s : ZMod q,lineSum x a s) +
      (∑ _a : Fin 3,∑ _s : ZMod q,(1:ℝ)) := by
    simp_rw [show ∀ z : ℝ,(z-1)^2=z^2-2*z+1 by intro z; ring,
      Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [h₃,hs,h₁,h₂,objective]
  ring

theorem quadratic_lower (x : Cell q→ℝ) :
    (-3:ℝ)*(∑ u, (x u)^2)≤qform (latin q) x := by
  have h : 0 ≤ ∑ a : Fin 3,∑ s : ZMod q,(lineSum x a s)^2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  rw [incidence_square] at h
  linarith

theorem value_of_line_sums {S : Finset (Cell q)} (x : Cell q→ℝ)
    (hs : supported S x) (hx : ∀ u,0≤x u) (hline : ∀ a s,lineSum x a s=1) :
    valueOn (latin q) S 3 q := by
  refine ⟨⟨x,hs,hx,?_⟩,?_⟩
  · rw [objective_squares]
    simp [hline]
  · intro y _ _
    rw [objective_squares]
    have h : 0 ≤ ∑ a : Fin 3,∑ s : ZMod q,(lineSum y a s-1)^2 :=
      Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))
    linarith

end
end Cardoso
