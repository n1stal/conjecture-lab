module
public import FMPConvexClosure
@[expose] public section
namespace FMPShifted
open Finset Polynomial FMPCoproduct
noncomputable section
set_option maxHeartbeats 1000000

/-- All shifted skew diagrams, allowing empty rows and the empty diagram.
The outer and inner partitions are strict with trailing zeros in the inner one. -/
structure RawShape where
  n:ℕ
  r:ℕ
  L:ℕ→ℕ
  M:ℕ→ℕ
  hr:r≤ n
  outer_pos:∀i,i< n→0< L i
  outer_strict:∀i j,i< j→j< n→L j< L i
  inner_pos:∀i,i< r→0< M i
  inner_strict:∀i j,i< j→j< r→M j< M i
  inner_zero:∀i,r≤ i→M i=0
  included:∀i,i< n→M i≤ L i

def RawShape.outerShape (S:RawShape):Shape where
  n:=S.n
  r:=0
  L:=S.L
  M:=fun _=>0
  hr:=Nat.zero_le _
  outer_pos:=S.outer_pos
  outer_strict:=S.outer_strict
  inner_pos:=by intro i hi;omega
  inner_strict:=by intro i j hij hj;omega
  inner_zero:=by intro _ _;rfl
  nonempty:=S.outer_pos

abbrev RawShape.Cell (S:RawShape):=Σ i:Fin S.n,{b:Fin (S.L i.val+ 1)//S.M i.val< b.val}

def RawShape.row {S:RawShape}(x:S.Cell):ℕ:=x.1.val
def RawShape.relcol {S:RawShape}(x:S.Cell):ℕ:=x.2.val.val
def RawShape.col {S:RawShape}(x:S.Cell):ℕ:=RawShape.row x+ RawShape.relcol x-1
def RawShape.cellLE {S:RawShape}(x y:S.Cell):Prop:=RawShape.row x≤ RawShape.row y∧RawShape.col x≤ RawShape.col y

def RawShape.OrderMaps (S:RawShape)(t:ℕ):=
  {f:S.Cell→Fin t//∀x y,RawShape.cellLE x y→f x≤ f y}
def RawShape.orderCount (S:RawShape)(t:ℕ):ℕ:=Nat.card (S.OrderMaps t)
def RawShape.IsOrderPolynomial (S:RawShape)(P:ℚ[X]):Prop:=
  ∀t:ℕ,P.eval (t:ℚ)=(S.orderCount t:ℚ)

def RawShape.skewSubset (S:RawShape):Finset S.outerShape.Cell := by
  classical
  letI : Fintype S.outerShape.Cell := Fintype.ofFinite _
  exact univ.filter (fun x=>S.M (Shape.row x)< Shape.relcol x)

theorem RawShape.mem_skewSubset (S:RawShape)(x:S.outerShape.Cell):
    x∈S.skewSubset↔S.M (Shape.row x)< Shape.relcol x:=by
  classical
  simp [RawShape.skewSubset]

theorem RawShape.inner_endpoint_mono (S:RawShape)(i j:ℕ)(hij:i≤ j)(hj:j< S.r):
    j+ S.M j≤ i+ S.M i:=by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have hh:S.M (j+ 1)< S.M j:=S.inner_strict j (j+ 1) (by omega) hj
    have h:=ih (by omega)
    omega

theorem RawShape.skew_filter (S:RawShape)(x y:S.outerShape.Cell)
    (hx:x∈S.skewSubset)(hxy:Shape.cellLE x y):y∈S.skewSubset:=by
  rw [S.mem_skewSubset] at hx ⊢
  by_contra! hn
  have hyr:Shape.row y< S.r:=by
    by_contra! h
    rw [S.inner_zero _ h] at hn
    have hp:=S.outerShape.relcol_pos y
    omega
  have hm:=S.inner_endpoint_mono (Shape.row x) (Shape.row y) hxy.1 hyr
  have hcol:=hxy.2
  unfold Shape.col at hcol
  have hp:=S.outerShape.relcol_pos x
  have hq:=S.outerShape.relcol_pos y
  omega

theorem RawShape.skew_convex (S:RawShape):ConvexCells S.outerShape S.skewSubset:=by
  intro x hx y hy z hxz hzy
  exact S.skew_filter x z hx hxz

def RawShape.skewEquiv (S:RawShape):↥S.skewSubset≃S.Cell where
  toFun x:=⟨x.val.1,⟨x.val.2.val,(S.mem_skewSubset x.val).mp x.property⟩⟩
  invFun x:=⟨⟨x.1,⟨x.2.val,by change 0 < x.2.val.val;exact Nat.zero_lt_of_lt x.2.property⟩⟩,
    (S.mem_skewSubset _).mpr x.2.property⟩
  left_inv x:=by
    apply Subtype.ext
    cases x with | mk x hx =>
      cases x with | mk i b =>
        cases b
        rfl
  right_inv x:=by
    rcases x with ⟨i,b⟩
    rcases b with ⟨b,hb⟩
    rfl

def RawShape.mapsEquiv (S:RawShape)(t:ℕ):
    Maps (@Shape.cellLE S.outerShape) S.skewSubset t≃S.OrderMaps t where
  toFun f:=⟨fun x=>f.val (S.skewEquiv.symm x),fun x y h=>f.property _ _ (by change RawShape.cellLE x y;exact h)⟩
  invFun f:=⟨fun x=>f.val (S.skewEquiv x),fun x y h=>f.property _ _ (by change Shape.cellLE x.val y.val;exact h)⟩
  left_inv f:=by apply Subtype.ext;funext x;simp
  right_inv f:=by apply Subtype.ext;funext x;simp

theorem RawShape.all_nonnegative_of_connected
    (hlin:∀ T:Shape,T.Connected→0< T.n→∀ P:ℚ[X],T.IsOrderPolynomial P→0≤ P.coeff 1)
    (S:RawShape){P:ℚ[X]}(hP:S.IsOrderPolynomial P)(j:ℕ):0≤ P.coeff j:=by
  have hp:P=omegaPoly (@Shape.cellLE S.outerShape) S.skewSubset:=by
    apply FMPAlgebra.eval_nat_ext
    intro t
    rw [hP,omegaPoly_eval]
    exact_mod_cast (Nat.card_congr (S.mapsEquiv t)).symm
  rw [hp]
  exact nonnegative_of_linear (@Shape.cellLE S.outerShape) (convex_closed S.outerShape)
    (convex_linear S.outerShape hlin) _ S.skew_convex j

theorem RawShape.orderPolynomial_exists (S:RawShape):∃ P:ℚ[X],S.IsOrderPolynomial P:=by
  refine ⟨omegaPoly (@Shape.cellLE S.outerShape) S.skewSubset,?_⟩
  intro t
  rw [omegaPoly_eval]
  exact_mod_cast Nat.card_congr (S.mapsEquiv t)

#print axioms RawShape.all_nonnegative_of_connected
#print axioms RawShape.orderPolynomial_exists
end
end FMPShifted
