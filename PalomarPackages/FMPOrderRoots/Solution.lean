module
public import PosetCounts
public import StarRoots
@[expose] public section
open Polynomial Finset Set
namespace FMPOrderRoots

theorem roots_bounded_family (k:ℕ) (a:ℝ) (ha0:a∈Ioo (0:ℝ) (1/2)) :
    ∃ (α:Type) (_:Fintype α) (le:α→α→Prop) (p:ℝ[X]) (Z:Finset ℝ) (t:ℝ),
      PosetAxioms le ∧ IsOrderPolynomial le p ∧ Z.card=k ∧
      t∈Ioo (0:ℝ) (1/2) ∧ a≤t ∧ (∀ x∈Z, a<x ∧ x≤t) ∧
      (∀ x:ℝ, x∈Ioo (0:ℝ) 1 ∧ p.eval x=0 ↔ x∈Z) ∧
      (∀ x∈Z, p.derivative.eval x≠0) := by
  classical
  induction k with
  | zero =>
    refine ⟨Option (Fin 0), inferInstance, starRel, X, ∅, a,starAxioms 0,?_,rfl,ha0,le_rfl,?_,?_,?_⟩
    · intro q; rw [starMapCount]; simp
    · simp
    · intro x
      constructor
      · rintro ⟨hx,h⟩
        rw [eval_X] at h
        exfalso
        linarith [hx.1]
      · intro hx
        simp at hx
    · simp
  | succ k ih =>
    obtain ⟨α,fin,le,p,Z,t,ha,horder,hcard,ht,hat,hbound,hroots,hsimp⟩:=ih
    let _ : Fintype α := fin
    obtain ⟨n,r,hn,he,htr,hrhalf,hroot,hsimple,hunique⟩:=exists_star_root_after t ht
    have hr:r∈Ioo (0:ℝ) 1 := ⟨ht.1.trans htr,by linarith⟩
    have hnot:r∉Z := fun h=>not_le_of_gt htr (hbound r h).2
    have hpr:p.eval r≠0 := fun h=>hnot ((hroots r).mp ⟨hr,h⟩)
    let s:=starPoly n
    refine ⟨α ⊕ Option (Fin (2*n)), inferInstance, sumRel le starRel,p*s,insert r Z,r,
      sumAxioms ha (starAxioms _),sum_actual_order horder (star_actual_order n hn he),
      ?_,⟨hr.1,hrhalf⟩,hat.trans htr.le,?_,?_,?_⟩
    · rw [card_insert_of_notMem hnot,hcard]
    · intro x hx
      rcases mem_insert.mp hx with h|h
      · subst x; exact ⟨hat.trans_lt htr,le_rfl⟩
      · exact ⟨(hbound x h).1,(hbound x h).2.trans htr.le⟩
    · intro x
      constructor
      · rintro ⟨hx,hxroot⟩
        rw [eval_mul,mul_eq_zero] at hxroot
        rcases hxroot with hp|hq
        · exact mem_insert_of_mem ((hroots x).mp ⟨hx,hp⟩)
        · exact mem_insert.mpr (Or.inl ((hunique x hx).mp hq))
      · intro hx
        rcases mem_insert.mp hx with h|h
        · subst x
          exact ⟨hr,by rw [eval_mul,show s.eval r=0 from hroot,mul_zero]⟩
        · have h' := (hroots x).mpr h
          exact ⟨h'.1,by rw [eval_mul,h'.2,zero_mul]⟩
    · intro x hx
      rcases mem_insert.mp hx with h|h
      · subst x
        rw [derivative_mul,eval_add,eval_mul,eval_mul,show s.eval r=0 from hroot,mul_zero,zero_add]
        exact mul_ne_zero hpr hsimple.ne'
      · have h' := (hroots x).mpr h
        have hxs:s.eval x≠0 := by
          intro hz
          have heq:= (hunique x h'.1).mp hz
          exact hnot (heq ▸ h)
        rw [derivative_mul,eval_add,eval_mul,eval_mul,h'.2,zero_mul,add_zero]
        exact mul_ne_zero (hsimp x h) hxs

/-- Stronger answer: every root in (0,1) can be prescribed to lie above
any real threshold a with 0<a<1/2. -/
theorem fmp_all_simple_root_counts_near_half (k:ℕ) (a:ℝ)
    (ha:a∈Ioo (0:ℝ) (1/2)) :
    ∃ (α:Type) (_:Fintype α) (le:α→α→Prop) (p:ℝ[X]),
      PosetAxioms le ∧ IsOrderPolynomial le p ∧ HasExactlySimpleRoots p k ∧
      ∀ x∈Ioo (0:ℝ) 1, p.eval x=0→x∈Ioo a (1/2) := by
  obtain ⟨α,fin,le,p,Z,t,ha',ho,hcard,ht,hat,hbound,hr,hs⟩:=roots_bounded_family k a ha
  refine ⟨α,fin,le,p,ha',ho,⟨Z,hcard,hr,hs⟩,?_⟩
  intro x hx hroot
  have hb:=hbound x ((hr x).mp ⟨hx,hroot⟩)
  exact ⟨hb.1,hb.2.trans_lt ht.2⟩

/-- Every nonnegative number occurs as exactly that many distinct simple roots
of a finite poset order polynomial in (0,1). -/
theorem fmp_all_simple_root_counts (k:ℕ) :
    ∃ (α:Type) (_:Fintype α) (le:α→α→Prop) (p:ℝ[X]),
      PosetAxioms le ∧ IsOrderPolynomial le p ∧ HasExactlySimpleRoots p k := by
  obtain ⟨α,fin,le,p,ha,ho,hcount,_⟩:=fmp_all_simple_root_counts_near_half k (1/4) (by norm_num)
  exact ⟨α,fin,le,p,ha,ho,hcount⟩

#print axioms fmp_all_simple_root_counts
#print axioms fmp_all_simple_root_counts_near_half
end FMPOrderRoots
