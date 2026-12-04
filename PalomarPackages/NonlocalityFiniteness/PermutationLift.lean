module
public import Mathlib.Algebra.BigOperators.Field
public import ResourceTree
public import ExpectedUniversal
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.FieldSimp
@[expose] public section
noncomputable section
set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

open scoped BigOperators
namespace ExpectedPR
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Exact integer version of a rational finite NS probability table.
Row and column counts depend only on their local settings. -/
structure Counts (X Y U V:Type) [Fintype U] [Fintype V] where
  d : ℕ
  positive : 0<d
  left : X→U→ℕ
  right : Y→V→ℕ
  cell : X→Y→U→V→ℕ
  left_norm : ∀ x,∑ a,left x a=d
  right_norm : ∀ y,∑ b,right y b=d
  row : ∀ x y a,∑ b,cell x y a b=left x a
  col : ∀ x y b,∑ a,cell x y a b=right y b

section Lift
variable {X Y U V:Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
variable (C:Counts X Y U V)

abbrev LType (x:X) := Σ a:U,Fin (C.left x a)
abbrev RType (y:Y) := Σ b:V,Fin (C.right y b)
abbrev CellType (x:X)(y:Y) := Σ a:U,Σ b:V,Fin (C.cell x y a b)
abbrev CellSwapType (x:X)(y:Y) := Σ b:V,Σ a:U,Fin (C.cell x y a b)

def leftEquiv (x:X) : Fin C.d ≃ LType C x :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_sigma]
    simpa using (C.left_norm x).symm)

def rightEquiv (y:Y) : Fin C.d ≃ RType C y :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_sigma]
    simpa using (C.right_norm y).symm)

def leftAllocate (x:X)(y:Y)(a:U) :
    Fin (C.left x a) ≃ Σ b:V,Fin (C.cell x y a b) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_sigma]
    simpa using (C.row x y a).symm)

def rightAllocate (x:X)(y:Y)(b:V) :
    Fin (C.right y b) ≃ Σ a:U,Fin (C.cell x y a b) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_sigma]
    simpa using (C.col x y b).symm)

def splitLeft (x:X)(y:Y) : LType C x ≃ CellType C x y :=
  Equiv.sigmaCongrRight (leftAllocate C x y)

def splitRight (x:X)(y:Y) : RType C y ≃ CellSwapType C x y :=
  Equiv.sigmaCongrRight (rightAllocate C x y)

def swapCell (x:X)(y:Y) : CellType C x y ≃ CellSwapType C x y where
  toFun c := ⟨c.2.1,⟨c.1,c.2.2⟩⟩
  invFun c := ⟨c.2.1,⟨c.1,c.2.2⟩⟩
  left_inv c := by rcases c with ⟨a,⟨b,j⟩⟩; rfl
  right_inv c := by rcases c with ⟨b,⟨a,j⟩⟩; rfl

def toCell (x:X)(y:Y) : Fin C.d ≃ CellType C x y :=
  (leftEquiv C x).trans (splitLeft C x y)

/-- The actual lift permutation is the bijection matching equal integer
cell capacities on the two fixed local partitions. This is the
Forster--Wolf (2011) Lemma 5 rational construction. -/
def liftPerm (x:X)(y:Y) : Fin C.d ≃ Fin C.d :=
  (toCell C x y).trans ((swapCell C x y).trans
    ((splitRight C x y).symm.trans (rightEquiv C y).symm))

def leftRead (x:X)(a:Fin C.d) : U := (leftEquiv C x a).1
def rightRead (y:Y)(b:Fin C.d) : V := (rightEquiv C y b).1

lemma leftRead_toCell (x:X)(y:Y)(i:Fin C.d) :
    leftRead C x i=(toCell C x y i).1 := rfl

lemma rightRead_toCell (x:X)(y:Y)(i:Fin C.d) :
    rightRead C y (liftPerm C x y i)=(toCell C x y i).2.1 := by
  unfold rightRead liftPerm
  simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
  change ((splitRight C x y).symm (swapCell C x y (toCell C x y i))).1=_
  rfl

/-- A cell's fiber has precisely the prescribed integer capacity. -/
def fixedCellEquiv (x:X)(y:Y)(a:U)(b:V) :
    {c:CellType C x y // c.1=a ∧ c.2.1=b} ≃ Fin (C.cell x y a b) where
  toFun c := by
    rcases c with ⟨⟨u,⟨v,j⟩⟩,hu,hv⟩
    change u=a at hu
    change v=b at hv
    subst u
    subst v
    exact j
  invFun j := ⟨⟨a,⟨b,j⟩⟩,rfl,rfl⟩
  left_inv c := by
    rcases c with ⟨⟨u,⟨v,j⟩⟩,hu,hv⟩
    change u=a at hu
    change v=b at hv
    subst u
    subst v
    rfl
  right_inv j := rfl

theorem lift_cell_count (x:X)(y:Y)(a:U)(b:V) :
    Fintype.card {i:Fin C.d // leftRead C x i=a ∧
         rightRead C y (liftPerm C x y i)=b}
      =C.cell x y a b := by
  classical
  let e : {i:Fin C.d // leftRead C x i=a ∧
      rightRead C y (liftPerm C x y i)=b} ≃
    {c:CellType C x y // c.1=a ∧ c.2.1=b} :=
    (toCell C x y).subtypeEquiv (fun i=>by
      rw [leftRead_toCell,rightRead_toCell])
  rw [Fintype.card_congr e,Fintype.card_congr (fixedCellEquiv C x y a b),
    Fintype.card_fin]

end Lift

section NSRational
open FiniteQuantumNoUnit
variable {X Y U V:Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq U] [DecidableEq V]
variable [Nonempty X] [Nonempty Y]

/-- Every rational finite table has a common natural denominator,
chosen as the product of its finitely many positive denominators. -/
theorem common_denominator (P:NSBehavior X Y U V)
    (hr:∀ x y a b,∃ q:ℚ,P.prob x y a b=(q:ℝ)) :
    ∃ d:ℕ,0<d ∧ ∃ c:X→Y→U→V→ℕ,
      ∀ x y a b,P.prob x y a b=(c x y a b:ℝ)/(d:ℝ) := by
  classical
  choose q hq using hr
  let den (t:X×Y×U×V) := (q t.1 t.2.1 t.2.2.1 t.2.2.2).den
  let d := ∏ t:X×Y×U×V,den t
  have hd : 0<d := by
    unfold d
    apply Finset.prod_pos
    intro t ht
    exact Nat.pos_of_ne_zero (Rat.den_nz _)
  let c (x:X)(y:Y)(a:U)(b:V) :=
    (q x y a b).num.toNat*(d/(q x y a b).den)
  refine ⟨d,hd,c,?_⟩
  intro x y a b
  have hq0 : (0:ℚ)≤q x y a b := by
    exact_mod_cast (hq x y a b ▸ P.nonneg x y a b)
  have hn : 0≤(q x y a b).num := by rwa [←Rat.num_nonneg] at hq0
  have hdiv : (q x y a b).den∣d := by
    unfold d
    exact Finset.dvd_prod_of_mem den (Finset.mem_univ (x,y,a,b))
  have hmul : (d/(q x y a b).den)*(q x y a b).den=d :=
    Nat.div_mul_cancel hdiv
  have hmulR : ((d/(q x y a b).den:ℕ):ℝ)*((q x y a b).den:ℝ)=(d:ℝ) := by
    exact_mod_cast hmul
  rw [hq,Rat.cast_def]
  change ((q x y a b).num:ℝ)/((q x y a b).den:ℝ)=
    (((q x y a b).num.toNat*(d/(q x y a b).den):ℕ):ℝ)/(d:ℝ)
  push_cast
  have hcast : ((q x y a b).num.toNat:ℝ)=((q x y a b).num:ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hn)
  rw [hcast]
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr (Rat.den_nz _))
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd))).mpr
  rw [←hmulR]
  ring

/-- The NS equalities lift to literal integer row/column counts. -/
def countsOfDenominator (P:NSBehavior X Y U V) (d:ℕ)(hd:0<d)
    (c:X→Y→U→V→ℕ)
    (hc:∀ x y a b,P.prob x y a b=(c x y a b:ℝ)/(d:ℝ)) :
    Counts X Y U V := by
  classical
  let x0 := Classical.choice (inferInstance : Nonempty X)
  let y0 := Classical.choice (inferInstance : Nonempty Y)
  have hd0 : (d:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have row_count (x:X)(y:Y)(a:U) :
      ∑ b:V,c x y a b=∑ b:V,c x y0 a b := by
    have h : (∑ b:V,P.prob x y a b)=(∑ b:V,P.prob x y0 a b) := by
      rw [P.left_mass,P.left_mass]
    simp_rw [hc,←Finset.sum_div] at h
    have h' : (∑ b:V,(c x y a b:ℝ))=∑ b:V,(c x y0 a b:ℝ) := by
      field_simp [hd0] at h
      exact h
    exact_mod_cast h'
  have col_count (x:X)(y:Y)(b:V) :
      ∑ a:U,c x y a b=∑ a:U,c x0 y a b := by
    have h : (∑ a:U,P.prob x y a b)=(∑ a:U,P.prob x0 y a b) := by
      rw [P.right_mass,P.right_mass]
    simp_rw [hc,←Finset.sum_div] at h
    have h' : (∑ a:U,(c x y a b:ℝ))=∑ a:U,(c x0 y a b:ℝ) := by
      field_simp [hd0] at h
      exact h
    exact_mod_cast h'
  refine ⟨d,hd,fun x a=>∑ b,c x y0 a b,fun y b=>∑ a,c x0 y a b,c,?_,?_,
    row_count,col_count⟩
  · intro x
    have h : (∑ a:U,∑ b:V,P.prob x y0 a b)=1 := by
      simp_rw [P.left_mass]
      exact P.left_norm x
    simp_rw [hc,←Finset.sum_div] at h
    have h' : (∑ a:U,∑ b:V,(c x y0 a b:ℝ))=(d:ℝ) := by
      apply (div_eq_iff hd0).mp at h
      simpa using h
    exact_mod_cast h'
  · intro y
    have h : (∑ b:V,∑ a:U,P.prob x0 y a b)=1 := by
      simp_rw [P.right_mass]
      exact P.right_norm y
    simp_rw [hc,←Finset.sum_div] at h
    have h' : (∑ b:V,∑ a:U,(c x0 y a b:ℝ))=(d:ℝ) := by
      apply (div_eq_iff hd0).mp at h
      simpa using h
    exact_mod_cast h'

/-- Actual coarse-grained final law of the exact shared-randomness
crossed PR stopping protocol implementing the lift permutation. -/
def coarseFinal (C:Counts X Y U V) {k:ℕ}(P:Data X Y (Fin C.d) k)
    (x:X)(y:Y)(a:U)(b:V) : ℝ :=
  ∑ i:Fin C.d,∑ j:Fin C.d,
    if leftRead C x i=a ∧ rightRead C y j=b then
      letI : Nonempty (Fin C.d) := ⟨⟨0,C.positive⟩⟩
      finalLaw P x y i j else 0

theorem coarseFinal_exact (C:Counts X Y U V) {k:ℕ}
    (P:Data X Y (Fin C.d) k) (hp:P.perm=liftPerm C)
    (x:X)(y:Y)(a:U)(b:V) :
    coarseFinal C P x y a b=(C.cell x y a b:ℝ)/(C.d:ℝ) := by
  classical
  letI : Nonempty (Fin C.d) := ⟨⟨0,C.positive⟩⟩
  unfold coarseFinal
  simp_rw [finalLaw_exact,permutationLaw,hp,Fintype.card_fin]
  have hrow (i:Fin C.d) :
      (∑ j:Fin C.d,if leftRead C x i=a ∧ rightRead C y j=b then
        (if j=liftPerm C x y i then 1/(C.d:ℝ) else 0) else 0)=
      if leftRead C x i=a ∧ rightRead C y (liftPerm C x y i)=b then
        1/(C.d:ℝ) else 0 := by
    rw [Finset.sum_eq_single (liftPerm C x y i)]
    · simp
    · intro j hj hne; simp [hne]
    · simp
  simp_rw [hrow]
  rw [←Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]
  have hcount := lift_cell_count C x y a b
  rw [Fintype.card_subtype] at hcount
  rw [hcount]
  ring

/-- Literal full rational-target theorem: exact finite-alphabet
NS table with arbitrary rational entries, decoded from a crossed PR
protocol of finite expected stopping cost. The model-level main exact
law and common flags are in ExpectedUniversal and ParityPermutation. -/
theorem all_rational_NS_expected {P:NSBehavior X Y U V}
    (hr:∀ x y a b,∃ q:ℚ,P.prob x y a b=(q:ℝ)) :
    ∃ C:Counts X Y U V,∃ k:ℕ,∃ Q:Data X Y (Fin C.d) k,
      Q.perm=liftPerm C ∧ C.d≤2^k ∧ 2^k<2*C.d ∧
      ∀ x y a b,coarseFinal C Q x y a b=P.prob x y a b := by
  obtain ⟨d,hd,c,hc⟩ := common_denominator P hr
  let C := countsOfDenominator P d hd c hc
  letI : Nonempty (Fin C.d) := ⟨⟨0,C.positive⟩⟩
  obtain ⟨k,Q,hQ,h1,h2⟩ := data_of_perms (liftPerm C)
  refine ⟨C,k,Q,hQ,by simpa using h1,by simpa using h2,?_⟩
  intro x y a b
  rw [coarseFinal_exact C Q hQ]
  exact (hc x y a b).symm

end NSRational

#print axioms lift_cell_count
#print axioms common_denominator
#print axioms coarseFinal_exact
#print axioms all_rational_NS_expected
end ExpectedPR

