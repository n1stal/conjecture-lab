module
public import WagnerCoeff

@[expose] public section
namespace Wagner
open Finset MvPolynomial
variable {E:Type*} [Fintype E] [DecidableEq E]

theorem aCycle_subset (cycle:Finset E→Prop) (e f:E) {S A C:Finset E}
    (hS:S⊆efAvoid e f) (ha:aCycle cycle e f S A C) : S⊆A := by
  intro x hx
  have hh:=ha.2.2.2.2.1 (ha.2.2.2.1 (mem_insert_of_mem (mem_insert_of_mem hx)))
  have hn:=hS hx
  simp [efAvoid] at hn
  simpa [hn.1,hn.2] using hh

theorem avalue_zero_of_not_subset (cycle:Finset E→Prop) [DecidablePred cycle]
    (e f:E)(c:Finset E→Finset E→ℤ){S A:Finset E}(C:Finset E)
    (hS:S⊆efAvoid e f)(ha:¬S⊆A) : avalue cycle e f c S A C=0 :=
  ite_eq_right fun hc=>ha (aCycle_subset cycle e f hS hc)

theorem innerPoly_reindex (cycle:Finset E→Prop) [DecidablePred cycle]
    (e f:E)(c:Finset E→Finset E→ℤ)(S:Finset E)(hS:S⊆efAvoid e f) :
    innerPoly cycle e f c S =
      ∑ A∈((efAvoid e f)\S).powerset,
        monomial (expo A) (∑ C:Finset E,avalue cycle e f c S (A∪S) C) := by
  classical
  rw [innerPoly]
  calc
    _ = ∑ A∈((efAvoid e f).powerset.filter (S⊆·)),
        ∑ C:Finset E,monomial (expo (A\S)) (avalue cycle e f c S A C) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro A ha hn
      have hnot : ¬S⊆A := by simpa [mem_filter,ha] using hn
      apply sum_eq_zero
      intro C _
      rw [avalue_zero_of_not_subset cycle e f c C hS hnot,map_zero]
    _ = _ := by
      symm
      apply sum_bij (fun A _=>A∪S)
      · intro A ha
        rw [mem_powerset] at ha
        exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset (ha.trans sdiff_subset) hS),
          subset_union_right⟩
      · intro A ha B hb eq
        rw [mem_powerset] at ha hb
        ext x
        have he := Finset.ext_iff.mp eq x
        have hA : x∈A → x∉S := fun hx=>(mem_sdiff.mp (ha hx)).2
        have hB : x∈B → x∉S := fun hx=>(mem_sdiff.mp (hb hx)).2
        simp only [mem_union] at he
        tauto
      · intro A ha
        rw [mem_filter,mem_powerset] at ha
        refine ⟨A\S,mem_powerset.mpr ?_,?_⟩
        · intro x hx
          exact mem_sdiff.mpr ⟨ha.1 (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
        · ext x
          have hx : x∈S → x∈A := fun hz=>ha.2 hz
          simp only [mem_union,mem_sdiff]
          tauto
      · intro A ha
        rw [mem_powerset] at ha
        have he : (A∪S)\S=A := by
          ext x
          have hA : x∈A→x∉S := fun hx=>(mem_sdiff.mp (ha hx)).2
          simp only [mem_union,mem_sdiff]
          tauto
        rw [he,map_sum]

omit [Fintype E] in
theorem triple_expo_iff {S X Y O D U:Finset E}
    (hX:X⊆U\S)(hY:Y⊆U\S)(hOD:Disjoint O D) :
    expo S+expo X+expo Y=expOD O D ↔
      S⊆O ∧ expo X+expo Y=expOD (O\S) D := by
  constructor
  · intro h
    have hs:S⊆O := by
      intro x hx
      have hnX : x∉X := fun ha=>(mem_sdiff.mp (hX ha)).2 hx
      have hnY : x∉Y := fun ha=>(mem_sdiff.mp (hY ha)).2 hx
      have he := DFunLike.congr_fun h x
      simp only [expOD,Finsupp.add_apply,expo_apply] at he
      simp [hx,hnX,hnY] at he
      by_contra hn
      simp [hn] at he
      split at he <;> omega
    refine ⟨hs,?_⟩
    ext x
    have he := DFunLike.congr_fun h x
    simp only [expOD,Finsupp.add_apply,expo_apply,mem_sdiff] at *
    by_cases hx:x∈S
    · have hnX : x∉X := fun ha=>(mem_sdiff.mp (hX ha)).2 hx
      have hnY : x∉Y := fun ha=>(mem_sdiff.mp (hY ha)).2 hx
      have ho:=hs hx
      have hd:=Finset.disjoint_left.mp hOD ho
      simp [hx,hnX,hnY,ho,hd]
    · simpa [hx] using he
  · rintro ⟨hs,h⟩
    ext x
    have he := DFunLike.congr_fun h x
    simp only [expOD,Finsupp.add_apply,expo_apply,mem_sdiff] at *
    by_cases hx:x∈S
    · have hnX : x∉X := fun ha=>(mem_sdiff.mp (hX ha)).2 hx
      have hnY : x∉Y := fun ha=>(mem_sdiff.mp (hY ha)).2 hx
      have ho:=hs hx
      have hd:=Finset.disjoint_left.mp hOD ho
      simp [hx,hnX,hnY,ho,hd]
    · simpa [hx] using he

theorem coeff_sos_inner (cycle:Finset E→Prop) [DecidablePred cycle]
    (e f:E)(c:Finset E→Finset E→ℤ)(O D S:Finset E)
    (hOD:Disjoint O D)(hs:O∪D⊆efAvoid e f)(hS:S⊆efAvoid e f) :
    (monomial (expo S) 1 * innerPoly cycle e f c S ^ 2).coeff (expOD O D) =
    if S⊆O then ∑ A∈(O\S).powerset, ∑ C:Finset E, ∑ C':Finset E,
      avalue cycle e f c S (A∪D∪S) C *
      avalue cycle e f c S (((O\S)\A)∪D∪S) C' else 0 := by
  classical
  rw [innerPoly_reindex cycle e f c S hS,pow_two]
  simp only [mul_sum, sum_mul, coeff_sum, monomial_mul_monomial, one_mul,
    coeff_monomial]
  -- sums are in the order Y,X, because simp applied sum_mul last.
  let U := efAvoid e f
  let val := fun A:Finset E=>∑ C:Finset E,avalue cycle e f c S (A∪S) C
  have hval (X Y:Finset E): (∑ C':Finset E,∑ C:Finset E, avalue cycle e f c S (X∪S) C * avalue cycle e f c S (Y∪S) C')=val X*val Y := by
    simp only [val,sum_mul,mul_sum]
  simp_rw [hval]
  change (∑ Y∈(U\S).powerset, ∑ X∈(U\S).powerset,
    if expo S+(expo X+expo Y)=expOD O D then val X*val Y else 0)=_
  simp only [←add_assoc]
  rw [sum_comm]
  by_cases hSO:S⊆O
  · rw [ite_eq_left hSO]
    have he := pair_sum (R:=ℤ) (U\S) (O\S) D
      (disjoint_of_subset_left sdiff_subset hOD) (g:=fun X Y=>val X*val Y) (by
        intro x hx
        rw [mem_union] at hx
        rcases hx with hx|hx
        · exact mem_sdiff.mpr ⟨hs (mem_union_left D (mem_sdiff.mp hx).1),(mem_sdiff.mp hx).2⟩
        · exact mem_sdiff.mpr ⟨hs (mem_union_right O hx),
            fun hz=>Finset.disjoint_left.mp hOD (hSO hz) hx⟩)
    calc
      _ = ∑ X∈(U\S).powerset,∑ Y∈(U\S).powerset,
        if expo X+expo Y=expOD (O\S) D then val X*val Y else 0 := by
        apply sum_congr rfl; intro X hX
        apply sum_congr rfl; intro Y hY
        simp [triple_expo_iff (mem_powerset.mp hX) (mem_powerset.mp hY) hOD,hSO]
      _ = _ := by
        rw [he]
        apply sum_congr rfl
        intro A _
        simp only [val,sum_mul,mul_sum]
        rw [sum_comm]
  · rw [ite_eq_right hSO]
    apply sum_eq_zero; intro X hX
    apply sum_eq_zero; intro Y hY
    simp [triple_expo_iff (mem_powerset.mp hX) (mem_powerset.mp hY) hOD,hSO]

theorem coeffR_eq (cycle:Finset E→Prop) [DecidablePred cycle]
    (e f:E)(c:Finset E→Finset E→ℤ)(O D:Finset E)
    (hOD:Disjoint O D)(hs:O∪D⊆efAvoid e f) :
    (sosPoly cycle e f c).coeff (expOD O D)=coeffR cycle e f c O D := by
  classical
  rw [sosPoly,coeff_sum,coeffR]
  calc
    _ = ∑ S∈(efAvoid e f).powerset,
      if S⊆O then ∑ A∈(O\S).powerset, ∑ C:Finset E, ∑ C':Finset E,
      avalue cycle e f c S (A∪D∪S) C *
      avalue cycle e f c S (((O\S)\A)∪D∪S) C' else 0 := by
        apply sum_congr rfl; intro S hS
        exact coeff_sos_inner cycle e f c O D S hOD hs (mem_powerset.mp hS)
    _ = _ := by
      rw [←sum_filter]
      have he : ((efAvoid e f).powerset.filter (·⊆O))=O.powerset := by
        ext S
        simp only [mem_filter,mem_powerset]
        exact ⟨And.right,fun h=>⟨h.trans (subset_union_left.trans hs),h⟩⟩
      rw [he]

end Wagner
