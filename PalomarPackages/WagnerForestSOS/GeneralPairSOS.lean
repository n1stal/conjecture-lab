module
public import GeneralPairPoly

@[expose] public section
namespace Wagner
open Finset MvPolynomial
open scoped BigOperators
variable {E:Type*}[Fintype E][DecidableEq E] {R:Type*}[CommRing R]

noncomputable def cycleInner (cycle:Finset E→Prop)[DecidablePred cycle](e f:E)
    (c:Finset E→Finset E→R)(S:Finset E) : MvPolynomial E R :=
  ∑ A∈(efAvoid e f).powerset,∑ C:Finset E,
    monomial (expo (A\S)) (if aCycle cycle e f S A C then c S C else 0)

theorem cyclePairPoly_factor (cycle:Finset E→Prop)[DecidablePred cycle](e f:E)
    (c:Finset E→Finset E→R) :
    cyclePairPoly cycle e f (fun S C D=>c S C*c S D)=
    ∑ S∈(efAvoid e f).powerset,
      monomial (expo S) (1:R)*cycleInner cycle e f c S^2 := by
  classical
  let U:=(efAvoid e f).powerset
  let T (S A B C D:Finset E) := monomial (expo S+expo (A\S)+expo (B\S))
    (if aCycle cycle e f S A C ∧ aCycle cycle e f S B D then c S C*c S D else 0)
  have hi (S A B C D:Finset E) :
      (if aCycle cycle e f S A C ∧ aCycle cycle e f S B D then c S C*c S D else 0)=
        (if aCycle cycle e f S A C then c S C else 0)*
        (if aCycle cycle e f S B D then c S D else 0) := by
    by_cases h:aCycle cycle e f S A C <;> by_cases h':aCycle cycle e f S B D <;> simp [h,h']
  have hL : cyclePairPoly cycle e f (fun S C D=>c S C*c S D)=
      ∑ A∈U,∑ B∈U,∑ S∈U,∑ C:Finset E,∑ D:Finset E,T S A B C D := by
    simp [cyclePairPoly,cyclePairValue,T,U,map_sum]
  have hR : (∑ S∈U,monomial (expo S) (1:R)*cycleInner cycle e f c S^2)=
      ∑ S∈U,∑ A∈U,∑ C:Finset E,∑ B∈U,∑ D:Finset E,T S A B C D := by
    simp only [cycleInner,pow_two,mul_sum,sum_mul,monomial_mul_monomial,one_mul,←add_assoc,T,U,hi]
    apply sum_congr rfl; intro x _
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro C _
    apply sum_congr rfl; intro b _
    apply sum_congr rfl; intro D _
    rw [add_right_comm, mul_comm]
  rw [hL,show (efAvoid e f).powerset=U from rfl,hR]
  calc
    _ = ∑ A∈U,∑ S∈U,∑ B∈U,∑ C:Finset E,∑ D:Finset E,T S A B C D := by
      apply sum_congr rfl
      intro A _
      rw [sum_comm]
    _ = ∑ S∈U,∑ A∈U,∑ B∈U,∑ C:Finset E,∑ D:Finset E,T S A B C D := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro S _
      apply sum_congr rfl
      intro A _
      rw [sum_comm]

noncomputable def cyclePairPolyHom (cycle:Finset E→Prop)[DecidablePred cycle](e f:E) :
    (Finset E→Finset E→Finset E→R) →+ MvPolynomial E R where
  toFun := cyclePairPoly cycle e f
  map_zero' := by simp [cyclePairPoly,cyclePairValue]
  map_add' g h := by
    classical
    have hv (S A B:Finset E) : cyclePairValue cycle e f (g+h) S A B =
        cyclePairValue cycle e f g S A B+cyclePairValue cycle e f h S A B := by
      unfold cyclePairValue
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro C _
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro D _
      split <;> simp
    simp only [cyclePairPoly,hv,map_add,sum_add_distrib]

/-- Any finite number of coefficient functions per S, with completely arbitrary
coefficients depending on S and the unique cycle. -/
noncomputable def repeatedCycleSOS (cycle:Finset E→Prop)[DecidablePred cycle](e f:E)
    {m:ℕ}(c:Fin m→Finset E→Finset E→R) : MvPolynomial E R :=
  ∑ S∈(efAvoid e f).powerset,∑ j:Fin m,
    monomial (expo S) (1:R)*(cycleInner cycle e f (c j) S)^2

theorem repeatedCycleSOS_pair (cycle:Finset E→Prop)[DecidablePred cycle](e f:E)
    {m:ℕ}(c:Fin m→Finset E→Finset E→R) :
    cyclePairPoly cycle e f (fun S C D=>∑ j:Fin m,c j S C*c j S D)=
      repeatedCycleSOS cycle e f c := by
  let g (j:Fin m) (S C D:Finset E) := c j S C*c j S D
  have hg : (fun S C D=>∑ j:Fin m,c j S C*c j S D)=∑ j:Fin m,g j := by
    funext S C D
    simp [g,Finset.sum_apply]
  rw [hg]
  have hm := map_sum (cyclePairPolyHom (R:=R) cycle e f) (fun j:Fin m=>g j) Finset.univ
  change cyclePairPoly cycle e f (∑ j:Fin m,g j)=∑ j:Fin m,cyclePairPoly cycle e f (g j) at hm
  rw [hm]
  simp_rw [g,cyclePairPoly_factor]
  rw [repeatedCycleSOS,sum_comm]

#print axioms repeatedCycleSOS_pair
end Wagner
