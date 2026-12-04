module
public import Mathlib.Algebra.BigOperators.Field
public import PermutationLift
public import RationalConvex
@[expose] public section
noncomputable section
set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

open scoped BigOperators
open FiniteQuantumNoUnit
namespace ExpectedPR
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

section Polytope
variable {X Y U V:Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq U] [DecidableEq V]
variable [Nonempty X] [Nonempty Y]

abbrev TableIndex (X Y U V:Type) := X×Y×U×V
abbrev RowIndex (X Y U V:Type) := (X×Y) ⊕ ((X×Y×U) ⊕ (X×Y×V))
abbrev scenarios (X Y:Type) [Fintype X] [Fintype Y] :=
  Fintype.card X * Fintype.card Y

def normalizeSelector {F:Type} [Zero F] [One F]
    (x:X)(y:Y)(i:TableIndex X Y U V) : F :=
  if i.1=x then if i.2.1=y then 1 else 0 else 0

def leftSelector {F:Type} [Zero F] [One F]
    (x:X)(y:Y)(a:U)(i:TableIndex X Y U V) : F :=
  if i.1=x then if i.2.1=y then if i.2.2.1=a then 1 else 0 else 0 else 0

def rightSelector {F:Type} [Zero F] [One F]
    (x:X)(y:Y)(b:V)(i:TableIndex X Y U V) : F :=
  if i.1=x then if i.2.1=y then if i.2.2.2=b then 1 else 0 else 0 else 0

lemma sum_normalize_select {F:Type} [CommSemiring F]
    (w:TableIndex X Y U V→F)(x:X)(y:Y) :
    (∑ i,normalizeSelector x y i * w i)=∑ a:U,∑ b:V,w (x,y,a,b) := by
  classical
  simp only [Fintype.sum_prod_type,normalizeSelector,Prod.fst,Prod.snd]
  simp [ite_mul,Finset.sum_ite_irrel]

lemma sum_left_select {F:Type} [CommSemiring F]
    (w:TableIndex X Y U V→F)(x:X)(y:Y)(a:U) :
    (∑ i,leftSelector x y a i * w i)=∑ b:V,w (x,y,a,b) := by
  classical
  simp only [Fintype.sum_prod_type,leftSelector,Prod.fst,Prod.snd]
  simp [ite_mul,Finset.sum_ite_irrel]

lemma sum_right_select {F:Type} [CommSemiring F]
    (w:TableIndex X Y U V→F)(x:X)(y:Y)(b:V) :
    (∑ i,rightSelector x y b i * w i)=∑ a:U,w (x,y,a,b) := by
  classical
  simp only [Fintype.sum_prod_type,rightSelector,Prod.fst,Prod.snd]
  simp [ite_mul,Finset.sum_ite_irrel]

/-- Rational affine constraints for the flattened table divided by the
number of setting pairs. The normalization row for each context is 1/(|X||Y|).
The other rows enforce all marginal equalities to fixed base settings. -/
def tableMatrix {F:Type} [Ring F] (x0:X)(y0:Y) :
    Matrix (RowIndex X Y U V) (TableIndex X Y U V) F :=
  fun j i=>match j with
  | .inl xy => normalizeSelector xy.1 xy.2 i
  | .inr (.inl xya) =>
    leftSelector xya.1 xya.2.1 xya.2.2 i-
      leftSelector xya.1 y0 xya.2.2 i
  | .inr (.inr xyb) =>
    rightSelector xyb.1 xyb.2.1 xyb.2.2 i-
      rightSelector x0 xyb.2.1 xyb.2.2 i

def tableRhs {F:Type} [DivisionRing F] : RowIndex X Y U V→F :=
  fun j=>match j with
  | .inl _ => 1/(scenarios X Y:F)
  | .inr _ =>0

lemma tableMatrix_cast (x0:X)(y0:Y)
    (j:RowIndex X Y U V)(i:TableIndex X Y U V) :
    (tableMatrix (F:=ℚ) x0 y0 j i:ℝ)=tableMatrix (F:=ℝ) x0 y0 j i := by
  rcases j with xy|xya|xyb <;>
    simp only [tableMatrix,normalizeSelector,leftSelector,rightSelector,Rat.cast_sub] <;>
    split_ifs <;> norm_num

lemma tableRhs_cast (j:RowIndex X Y U V) :
    (tableRhs (F:=ℚ) j:ℝ)=tableRhs (F:=ℝ) j := by
  rcases j with xy|z <;> simp [tableRhs]

lemma matrix_norm_row {F:Type} [CommRing F] (x0:X)(y0:Y)
    (w:TableIndex X Y U V→F)(x:X)(y:Y) :
    (∑ i,tableMatrix x0 y0 (.inl (x,y)) i*w i)=
      ∑ a:U,∑ b:V,w (x,y,a,b) := sum_normalize_select w x y

lemma matrix_left_row {F:Type} [CommRing F] (x0:X)(y0:Y)
    (w:TableIndex X Y U V→F)(x:X)(y:Y)(a:U) :
    (∑ i,tableMatrix x0 y0 (.inr (.inl (x,y,a))) i*w i)=
      (∑ b:V,w (x,y,a,b))-(∑ b:V,w (x,y0,a,b)) := by
  simp only [tableMatrix,Prod.fst,Prod.snd,sub_mul,Finset.sum_sub_distrib]
  rw [sum_left_select,sum_left_select]

lemma matrix_right_row {F:Type} [CommRing F] (x0:X)(y0:Y)
    (w:TableIndex X Y U V→F)(x:X)(y:Y)(b:V) :
    (∑ i,tableMatrix x0 y0 (.inr (.inr (x,y,b))) i*w i)=
      (∑ a:U,w (x,y,a,b))-(∑ a:U,w (x0,y,a,b)) := by
  simp only [tableMatrix,Prod.fst,Prod.snd,sub_mul,Finset.sum_sub_distrib]
  rw [sum_right_select,sum_right_select]

lemma scenarios_pos : 0<scenarios X Y :=
  Nat.mul_pos Fintype.card_pos Fintype.card_pos

def scaledTable (P:NSBehavior X Y U V) : TableIndex X Y U V→ℝ :=
  fun i=>P.prob i.1 i.2.1 i.2.2.1 i.2.2.2/(scenarios X Y:ℝ)

lemma scaledTable_nonneg (P:NSBehavior X Y U V)(i:TableIndex X Y U V) :
    0≤scaledTable P i := div_nonneg (P.nonneg _ _ _ _) (by positivity)

lemma scaledTable_norm (P:NSBehavior X Y U V) :
    ∑ i,scaledTable P i=1 := by
  classical
  have hp : (0:ℝ)<scenarios X Y := Nat.cast_pos.mpr scenarios_pos
  have hxy (x:X)(y:Y) : (∑ a:U,∑ b:V,scaledTable P (x,y,a,b))=
      1/(scenarios X Y:ℝ) := by
    simp only [scaledTable,Prod.fst,Prod.snd,←Finset.sum_div]
    simp_rw [P.left_mass]
    rw [P.left_norm]
  simp only [Fintype.sum_prod_type]
  simp_rw [hxy]
  simp [Finset.sum_const,nsmul_eq_mul,scenarios]

lemma scaledTable_feasible (P:NSBehavior X Y U V)(x0:X)(y0:Y)
    (j:RowIndex X Y U V) :
    (∑ i,(tableMatrix (F:=ℚ) x0 y0 j i:ℝ)*scaledTable P i)=
      (tableRhs (F:=ℚ) j:ℝ) := by
  classical
  simp_rw [tableMatrix_cast,tableRhs_cast]
  rcases j with ⟨x,y⟩|⟨x,y,a⟩|⟨x,y,b⟩
  · rw [matrix_norm_row]
    simp only [tableRhs,scaledTable,Prod.fst,Prod.snd,←Finset.sum_div]
    simp_rw [P.left_mass]
    rw [P.left_norm]
  · rw [matrix_left_row]
    simp only [tableRhs,scaledTable,Prod.fst,Prod.snd,←Finset.sum_div]
    rw [P.left_mass,P.left_mass,sub_self]
  · rw [matrix_right_row]
    simp only [tableRhs,scaledTable,Prod.fst,Prod.snd,←Finset.sum_div]
    rw [P.right_mass,P.right_mass,sub_self]

/-- A nonnegative rational point satisfying the literal NS matrix rows
decodes into an actual NSBehavior, without any relaxation. -/
def rationalBehavior (x0:X)(y0:Y)(q:TableIndex X Y U V→ℚ)
    (hq:∀ i,0≤q i)
    (hM:∀ j:RowIndex X Y U V,
       (∑ i,tableMatrix x0 y0 j i*q i)=tableRhs j) :
    NSBehavior X Y U V := by
  classical
  let p (x:X)(y:Y)(a:U)(b:V) : ℝ := (scenarios X Y:ℝ)*(q (x,y,a,b):ℝ)
  have hcast (j:RowIndex X Y U V) :
      (∑ i,tableMatrix (F:=ℝ) x0 y0 j i*(q i:ℝ))=tableRhs (F:=ℝ) j := by
    have h : ((∑ i,tableMatrix (F:=ℚ) x0 y0 j i*q i:ℚ):ℝ)=
        (tableRhs (F:=ℚ) j:ℝ) := congrArg (fun t:ℚ=>(t:ℝ)) (hM j)
    push_cast at h
    simpa only [tableMatrix_cast,tableRhs_cast] using h
  have norm (x:X)(y:Y) : ∑ a:U,∑ b:V,p x y a b=1 := by
    have h := hcast (.inl (x,y))
    rw [matrix_norm_row] at h
    change (∑ a:U,∑ b:V,(q (x,y,a,b):ℝ))=1/(scenarios X Y:ℝ) at h
    simp only [p,←Finset.mul_sum]
    rw [h]
    field_simp [ne_of_gt (Nat.cast_pos.mpr scenarios_pos:0<(scenarios X Y:ℝ))]
  have leftEq (x:X)(y:Y)(a:U) : ∑ b:V,p x y a b=∑ b:V,p x y0 a b := by
    have h := hcast (.inr (.inl (x,y,a)))
    rw [matrix_left_row] at h
    change (∑ b:V,(q (x,y,a,b):ℝ))-(∑ b:V,(q (x,y0,a,b):ℝ))=0 at h
    simp only [p,←Finset.mul_sum]
    rw [sub_eq_zero.mp h]
  have rightEq (x:X)(y:Y)(b:V) : ∑ a:U,p x y a b=∑ a:U,p x0 y a b := by
    have h := hcast (.inr (.inr (x,y,b)))
    rw [matrix_right_row] at h
    change (∑ a:U,(q (x,y,a,b):ℝ))-(∑ a:U,(q (x0,y,a,b):ℝ))=0 at h
    simp only [p,←Finset.mul_sum]
    rw [sub_eq_zero.mp h]
  refine ⟨p,fun x a=>∑ b:V,p x y0 a b,fun y b=>∑ a:U,p x0 y a b,
     ?_,leftEq,rightEq,?_,?_⟩
  · intro x y a b
    exact mul_nonneg (by positivity) (by exact_mod_cast hq (x,y,a,b))
  · intro x
    exact norm x y0
  · intro y
    rw [Finset.sum_comm]
    exact norm x0 y

lemma rationalBehavior_prob (x0:X)(y0:Y)(q:TableIndex X Y U V→ℚ)
    (hq:∀ i,0≤q i)
    (hM:∀ j:RowIndex X Y U V,
       (∑ i,tableMatrix x0 y0 j i*q i)=tableRhs j)
    (x:X)(y:Y)(a:U)(b:V) :
    (rationalBehavior x0 y0 q hq hM).prob x y a b=
      (scenarios X Y:ℝ)*(q (x,y,a,b):ℝ) := rfl

/-- Every real finite NS table is a finite convex mixture of rational
NS tables. No assumption of rational entries on the requested target. -/
theorem all_NS_rational_mixture (P:NSBehavior X Y U V) :
    ∃ N:ℕ,∃ w:Fin N→ℝ,∃ R:Fin N→NSBehavior X Y U V,
      (∀ j,0≤w j) ∧ (∑ j,w j=1) ∧
      (∀ j x y a b,∃ q:ℚ,(R j).prob x y a b=(q:ℝ)) ∧
      (∀ x y a b,P.prob x y a b=∑ j,w j*(R j).prob x y a b) := by
  classical
  let x0 := Classical.choice (inferInstance : Nonempty X)
  let y0 := Classical.choice (inferInstance : Nonempty Y)
  obtain ⟨N,w,q,hw,hwn,hq,hqn,hM,hRep⟩ :=
    RationalConvex.decomposition
      (tableMatrix (F:=ℚ) x0 y0) (tableRhs (F:=ℚ))
      (scaledTable P) (scaledTable_nonneg P) (scaledTable_norm P)
      (scaledTable_feasible P x0 y0)
  let R (j:Fin N) := rationalBehavior x0 y0 (q j) (hq j) (hM j)
  refine ⟨N,w,R,hw,hwn,?_,?_⟩
  · intro j x y a b
    refine ⟨(scenarios X Y:ℚ)*q j (x,y,a,b),?_⟩
    unfold R
    rw [rationalBehavior_prob]
    push_cast
    rfl
  · intro x y a b
    have hn : (scenarios X Y:ℝ)≠0 := ne_of_gt (Nat.cast_pos.mpr scenarios_pos)
    have h := hRep (x,y,a,b)
    change P.prob x y a b/(scenarios X Y:ℝ)=_ at h
    unfold R
    simp_rw [rationalBehavior_prob]
    calc
      P.prob x y a b=(scenarios X Y:ℝ)*(∑ j,w j*(q j (x,y,a,b):ℝ)) := by
        rw [←h]
        field_simp [hn] <;> ring
      _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl
                  intro j hj; ring

/-- Exact arbitrary-real finite nonsignalling target. The protocol
selects a finite rational component using ordinary shared randomness,
then executes its crossed PR repetition. All component costs are
finite and each component stops almost surely. -/
theorem all_real_finite_NS_expected (P:NSBehavior X Y U V) :
    ∃ N:ℕ,∃ w:Fin N→ℝ,∃ C:Fin N→Counts X Y U V,
      ∃ k:Fin N→ℕ,∃ Q:(j:Fin N)→Data X Y (Fin (C j).d) (k j),
        (∀ j,0≤w j) ∧ (∑ j,w j=1) ∧
        (∀ j,(Q j).perm=liftPerm (C j) ∧
          (C j).d≤2^(k j) ∧ 2^(k j)<2*(C j).d) ∧
        (∀ x y a b,P.prob x y a b=∑ j,w j*coarseFinal (C j) (Q j) x y a b) := by
  classical
  obtain ⟨N,w,R,hw,hwn,hRat,hRep⟩:=all_NS_rational_mixture P
  have H (j:Fin N) := all_rational_NS_expected (hRat j)
  choose C k Q hQ hd hh he using H
  refine ⟨N,w,C,k,Q,hw,hwn,fun j=>⟨hQ j,hd j,hh j⟩,?_⟩
  intro x y a b
  rw [hRep]
  apply Finset.sum_congr rfl
  intro j hj
  rw [he j]

end Polytope

#print axioms all_NS_rational_mixture
#print axioms all_real_finite_NS_expected
end ExpectedPR
