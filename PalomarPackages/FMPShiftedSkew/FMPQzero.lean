module
public import FMPQone
@[expose] public section
namespace FMPShifted
open Polynomial
noncomputable section

def shiftShape (S:Shape) (hn:0<S.n) (hr:S.r=S.n) : Shape := by
  let a:=S.M (S.n-1)
  have hmin : ∀i<S.n,a≤S.M i:=by
    intro i hi
    by_cases h:i=S.n-1
    · simp [a,h]
    · exact (S.inner_strict i (S.n-1) (by omega) (by omega)).le
  have hL : ∀i<S.n,a<S.L i:=fun i hi=>lt_of_le_of_lt (hmin i hi) (S.nonempty i hi)
  exact {
    n:=S.n
    r:=S.n-1
    L:=fun i=>S.L i-a
    M:=fun i=>S.M i-a
    hr:=Nat.sub_le _ _
    outer_pos:=fun i hi=>Nat.sub_pos_of_lt (hL i hi)
    outer_strict:=fun i j hij hj=>by
      have hh:=S.outer_strict i j hij hj
      have ha:=hL j hj
      omega
    inner_pos:=fun i hi=>by
      have hh:=S.inner_strict i (S.n-1) hi (by omega)
      omega
    inner_strict:=fun i j hij hj=>by
      have hh:=S.inner_strict i j hij (by omega)
      have ha:=hmin j (by omega)
      omega
    inner_zero:=fun i hi=>by
      by_cases h:i=S.n-1
      · simp [a,h]
      · rw [S.inner_zero i (by omega)]; simp
    nonempty:=fun i hi=>by
      have hh:=S.nonempty i hi
      have ha:=hmin i hi
      omega
  }

theorem shift_connected (S:Shape) (hn:0<S.n) (hr:S.r=S.n) (hc:S.Connected) :
    (shiftShape S hn hr).Connected := by
  intro i hi
  exact Nat.sub_le_sub_right (hc i hi) _

theorem shift_qone (S:Shape) (hn:0<S.n) (hr:S.r=S.n):
    (shiftShape S hn hr).n-(shiftShape S hn hr).r=1 := by
  change S.n-(S.n-1)=1
  omega

theorem shift_inner_min (S:Shape) (hn:0<S.n) (hr:S.r=S.n) {i:ℕ} (hi:i<S.n):
    S.M (S.n-1)≤S.M i := by
  rcases eq_or_lt_of_le (show i≤S.n-1 by omega) with h|h
  · simp [h]
  · exact (S.inner_strict i (S.n-1) h (by omega)).le

def shiftCells (S:Shape) (hn:0<S.n) (hr:S.r=S.n):
    S.Cell ≃ (shiftShape S hn hr).Cell := by
  let T:=shiftShape S hn hr
  let a:=S.M (S.n-1)
  refine {
    toFun:=fun x=> T.mkCell (Shape.row x) (Shape.relcol x-a) x.1.isLt ?_ ?_
    invFun:=fun x=> S.mkCell (Shape.row x) (Shape.relcol x+a) x.1.isLt ?_ ?_
    left_inv:=?_
    right_inv:=?_}
  · have h:=S.relcol_gt_inner x
    have ha:=shift_inner_min S hn hr x.1.isLt
    change S.M (Shape.row x)-a<Shape.relcol x-a
    change a≤S.M (Shape.row x) at ha
    omega
  · have h:=S.relcol_le x
    change Shape.relcol x-a≤S.L (Shape.row x)-a
    exact Nat.sub_le_sub_right h a
  · have h:=T.relcol_gt_inner x
    change S.M (Shape.row x)-a<Shape.relcol x at h
    omega
  · have h:=T.relcol_le x
    have hmin:=shift_inner_min S hn hr x.1.isLt
    have hl:=S.nonempty (Shape.row x) x.1.isLt
    change a≤S.M (Shape.row x) at hmin
    change Shape.relcol x≤S.L (Shape.row x)-a at h
    omega
  · intro x
    have h:=S.relcol_gt_inner x
    have ha:=shift_inner_min S hn hr x.1.isLt
    change a≤S.M (Shape.row x) at ha
    apply S.cellLE_antisymm
    · rw [Shape.cellLE_iff]
      change Shape.row x≤Shape.row x ∧ Shape.row x+(Shape.relcol x-a+a)≤Shape.row x+Shape.relcol x
      omega
    · rw [Shape.cellLE_iff]
      change Shape.row x≤Shape.row x ∧ Shape.row x+Shape.relcol x≤Shape.row x+(Shape.relcol x-a+a)
      omega
  · intro x
    apply T.cellLE_antisymm
    · rw [Shape.cellLE_iff]
      change Shape.row x≤Shape.row x ∧ Shape.row x+(Shape.relcol x+a-a)≤Shape.row x+Shape.relcol x
      omega
    · rw [Shape.cellLE_iff]
      change Shape.row x≤Shape.row x ∧ Shape.row x+Shape.relcol x≤Shape.row x+(Shape.relcol x+a-a)
      omega

theorem shiftCells_le (S:Shape) (hn:0<S.n) (hr:S.r=S.n) (x y:S.Cell):
    Shape.cellLE (shiftCells S hn hr x) (shiftCells S hn hr y) ↔ Shape.cellLE x y := by
  rw [Shape.cellLE_iff,Shape.cellLE_iff]
  change Shape.row x≤Shape.row y ∧
    Shape.row x+(Shape.relcol x-S.M (S.n-1))≤Shape.row y+(Shape.relcol y-S.M (S.n-1)) ↔ _
  have hx:=S.relcol_gt_inner x
  have hy:=S.relcol_gt_inner y
  have hax:=shift_inner_min S hn hr x.1.isLt
  have hay:=shift_inner_min S hn hr y.1.isLt
  change S.M (S.n-1)≤S.M (Shape.row x) at hax
  change S.M (S.n-1)≤S.M (Shape.row y) at hay
  omega

def shiftMaps (S:Shape) (hn:0<S.n) (hr:S.r=S.n) (t:ℕ):
    S.OrderMaps t ≃ (shiftShape S hn hr).OrderMaps t := by
  let e:=shiftCells S hn hr
  refine {
    toFun:=fun f=>⟨f.val∘e.symm,?_⟩
    invFun:=fun f=>⟨f.val∘e,?_⟩
    left_inv:=?_
    right_inv:=?_ }
  · intro x y hxy
    apply f.property
    apply (shiftCells_le S hn hr _ _).mp
    change Shape.cellLE (e (e.symm x)) (e (e.symm y))
    simpa using hxy
  · intro x y hxy
    exact f.property _ _ ((shiftCells_le S hn hr x y).mpr hxy)
  · intro f
    apply Subtype.ext
    funext x
    change f.val (e.symm (e x))=f.val x
    simp
  · intro f
    apply Subtype.ext
    funext x
    change f.val (e (e.symm x))=f.val x
    simp

theorem qzero_linear (S:Shape) (hn:0<S.n) (hc:S.Connected) (hq:S.n-S.r=0)
    {P:ℚ[X]} (hP:S.IsOrderPolynomial P):0≤P.coeff 1 := by
  have hr:S.r=S.n:=by have h:=S.hr;omega
  apply qone_linear (shiftShape S hn hr) (shift_connected S hn hr hc) (shift_qone S hn hr)
  intro t
  rw [hP t]
  unfold Shape.orderCount
  rw [Nat.card_congr (shiftMaps S hn hr t)]

#print axioms qzero_linear
end
end FMPShifted
