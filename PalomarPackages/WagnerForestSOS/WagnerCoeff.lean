module
public import WagnerPoly
@[expose] public section
namespace Wagner
open Finset MvPolynomial
variable {E:Type*} [DecidableEq E]
open scoped BigOperators
omit [DecidableEq E] in
theorem dummy (x:E) : x=x := rfl

theorem pair_expo_iff {X Y O D:Finset E} (h:Disjoint O D) :
    expo X + expo Y = expOD O D ↔ X∪Y=O∪D ∧ X∩Y=D := by
  have hd : ∀ z:E, z∈O → z∉D := fun z hz => Finset.disjoint_left.mp h hz
  constructor
  · intro hx
    constructor <;> ext z
    all_goals
      have hz := DFunLike.congr_fun hx z
      have hh := hd z
      simp only [expOD,Finsupp.add_apply,expo_apply] at hz
      simp only [mem_union,mem_inter]
      by_cases ho:z∈O <;> by_cases hd':z∈D <;>
        by_cases hX:z∈X <;> by_cases hY:z∈Y <;> simp_all
  · rintro ⟨hu,hi⟩
    ext z
    have hu' := Finset.ext_iff.mp hu z
    have hi' := Finset.ext_iff.mp hi z
    have hh := hd z
    simp only [mem_union,mem_inter] at hu' hi'
    simp only [expOD,Finsupp.add_apply,expo_apply]
    by_cases ho:z∈O <;> by_cases hd':z∈D <;>
        by_cases hX:z∈X <;> by_cases hY:z∈Y <;> simp_all

theorem pair_expo_iff_assign {X Y O D:Finset E} (h:Disjoint O D) :
    expo X + expo Y = expOD O D ↔
      D⊆X ∧ X⊆O∪D ∧ Y=(O\X)∪D := by
  rw [pair_expo_iff h]
  constructor
  · rintro ⟨hu,hi⟩
    refine ⟨?_,?_,?_⟩
    · rw [←hi]; exact inter_subset_left
    · rw [←hu]; exact subset_union_left
    · ext z
      have hu' := Finset.ext_iff.mp hu z
      have hi' := Finset.ext_iff.mp hi z
      simp only [mem_union,mem_inter,mem_sdiff] at *
      tauto
  · rintro ⟨hDX,hXO,rfl⟩
    constructor <;> ext z
    all_goals
      have ha : z∈D → z∈X := fun hz=>hDX hz
      have hb : z∈X → z∈O ∨ z∈D := fun hz => mem_union.mp (hXO hz)
      simp only [mem_union,mem_inter,mem_sdiff]
      tauto

theorem pair_sum {R:Type*} [AddCommMonoid R]
    (U O D:Finset E) (h:Disjoint O D) (hs:O∪D⊆U) (g:Finset E→Finset E→R) :
    (∑ X∈U.powerset, ∑ Y∈U.powerset,
      if expo X+expo Y=expOD O D then g X Y else 0) =
    ∑ A∈O.powerset,g (A∪D) ((O\A)∪D) := by
  classical
  have hinner (X:Finset E) :
    (∑ Y∈U.powerset, if expo X+expo Y=expOD O D then g X Y else 0) =
    if D⊆X ∧ X⊆O∪D then g X ((O\X)∪D) else 0 := by
    simp only [pair_expo_iff_assign h]
    split
    · rename_i hx
      have hm : (O\X)∪D ∈ U.powerset := by
        rw [mem_powerset]
        exact (union_subset (sdiff_subset.trans subset_union_left) subset_union_right).trans hs
      rw [sum_eq_single ((O\X)∪D)]
      · simp [hx]
      · intro Y _ hy
        simp [hy]
      · exact fun hn => False.elim (hn hm)
    · rename_i hx
      exact sum_eq_zero fun Y _ => ite_eq_right (fun hy=>hx ⟨hy.1,hy.2.1⟩)
  simp_rw [hinner]
  rw [←sum_filter]
  symm
  apply sum_bij (fun A _ => A∪D)
  · intro A ha
    rw [mem_powerset] at ha
    rw [mem_filter,mem_powerset]
    have hb := union_subset_union ha (Subset.refl D)
    exact ⟨hb.trans hs,subset_union_right,hb⟩
  · intro A ha B hb eq
    rw [mem_powerset] at ha hb
    ext z
    have hza := Finset.ext_iff.mp eq z
    have hd' : z∈D → z∉O := fun hz=>Finset.disjoint_right.mp h hz
    have h1 : z∈A → z∈O := fun hz=>ha hz
    have h2 : z∈B → z∈O := fun hz=>hb hz
    simp only [mem_union] at hza
    tauto
  · intro X hx
    rw [mem_filter,mem_powerset] at hx
    refine ⟨X∩O,mem_powerset.mpr inter_subset_right,?_⟩
    ext z
    have h1 : z∈D → z∈X := fun hz=>hx.2.1 hz
    have h2 : z∈X → z∈O ∨ z∈D := fun hz => mem_union.mp (hx.2.2 hz)
    simp only [mem_union,mem_inter]
    tauto
  · intro A _
    congr 1
    ext z
    have hdz : z∈O → z∉D := fun hz=>Finset.disjoint_left.mp h hz
    simp only [mem_union,mem_sdiff]
    tauto

variable [Fintype E]

theorem coeff_forest_mul (cycle:Finset E→Prop) [DecidablePred cycle]
    (e f:E)(T V O D:Finset E) (h:Disjoint O D) (hs:O∪D⊆efAvoid e f) :
    (forestPoly cycle e f T*forestPoly cycle e f V).coeff (expOD O D) =
    ∑ A∈O.powerset, fval cycle (A∪D∪T)*fval cycle (((O\A)∪D)∪V) := by
  classical
  simp only [forestPoly,sum_mul,mul_sum,coeff_sum,monomial_mul_monomial,coeff_monomial]
  rw [sum_comm]
  exact pair_sum (R:=ℤ) (efAvoid e f) O D h hs (fun X Y=>fval cycle (X∪T)*fval cycle (Y∪V))

theorem coeffL_eq (cycle:Finset E→Prop) [DecidablePred cycle]
    (e f:E)(O D:Finset E)(h:Disjoint O D)(hs:O∪D⊆efAvoid e f) :
    (rayleigh cycle e f).coeff (expOD O D) = coeffL cycle e f O D := by
  have hsub (p q:MvPolynomial E ℤ) : (p-q).coeff (expOD O D) = p.coeff (expOD O D)-q.coeff (expOD O D) :=
    map_sub (coeffAddMonoidHom (R:=ℤ) (σ:=E) (expOD O D)) p q
  rw [rayleigh,hsub,coeff_forest_mul _ _ _ _ _ _ _ h hs,
    coeff_forest_mul _ _ _ _ _ _ _ h hs,coeffL,sum_sub_distrib]
  congr 1 <;> apply sum_congr rfl <;> intro A _ <;> simp [union_insert,union_comm]

end Wagner
