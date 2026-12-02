module
public import GerlingWitness
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
@[expose] public section
namespace Gerling
open Classical Finset Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

def loopfreeB {n:ℕ}(G:Graph n)(S:Finset (Fin n)):Bool :=
  decide ((S.filter fun i=>G i i=true).card=0)

theorem loopfreeB_iff {n:ℕ}(G:Graph n)(S:Finset (Fin n)):
    loopfreeB G S=true↔LoopfreeOn G S := by
  unfold loopfreeB LoopfreeOn
  rw [decide_eq_true_eq,Finset.card_eq_zero]
  constructor
  · intro h i hi
    cases hg:G i i
    · rfl
    · have hm:i∈S.filter (fun i=>G i i=true):=mem_filter.mpr ⟨hi,hg⟩
      rw [h] at hm
      exact False.elim (notMem_empty _ hm)
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi,hg⟩:=mem_filter.mp hi
    rw [h i hi] at hg
    contradiction

def earlyNat {n:ℕ}(G:Graph n)(S:Finset (Fin n))(v:Fin n):ℕ :=
  (S.filter (fun u=>u<v ∧ G v u=true)).card

theorem earlyNat_eq {n:ℕ}(G:Graph n)(S:Finset (Fin n))(v:Fin n):
    earlyNat G S v=earlierCount G S v := rfl

def predNatural {n:ℕ}(G:Graph n)(y:ℕ)(S:Finset (Fin n)):ℕ :=
  if loopfreeB G S then ∏v∈S,(y-earlyNat G S v) else 0

theorem predNatural_eq {n:ℕ}(G:Graph n)(y:ℕ)(S:Finset (Fin n)):
    predNatural G y S=predictedCount G y S := by
  unfold predNatural predictedCount
  by_cases h:loopfreeB G S=true
  · simp [h,(loopfreeB_iff G S).mp h,earlyNat_eq]
  · have h':¬LoopfreeOn G S:=fun hh=>h ((loopfreeB_iff G S).mpr hh)
    simp [h,h']

def coeffNatural {n:ℕ}(G:Graph n)(y a:ℕ):ℕ :=
  ∑S:Finset (Fin n),if n-S.card=a then predNatural G y S else 0

theorem colourCount_coeff_sum {n:ℕ}(G:Graph n)(hs:∀i j,G i j=G j i)(hc:EarlierClique G)
    (y z N:ℕ)(hN:n≤N):
    colourCount G y z=∑a∈range (N+1),coeffNatural G y a*z^a := by
  rw [colourCount_eq_predicted G y hs hc]
  simp only [←predNatural_eq,coeffNatural,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  simp only [ite_mul,zero_mul]
  rw [Finset.sum_ite_eq]
  simp [show n-S.card<N+1 by omega]

noncomputable def predPoly {n:ℕ}(G:Graph n)(S:Finset (Fin n)):ℤ[X] :=
  if loopfreeB G S then ∏v∈S,(X-C (earlyNat G S v:ℤ)) else 0

noncomputable def coeffPoly {n:ℕ}(G:Graph n)(a:ℕ):ℤ[X] :=
  ∑S:Finset (Fin n),if n-S.card=a then predPoly G S else 0

theorem predPoly_eval {n:ℕ}(G:Graph n)(y:ℕ)(hy:n≤y)(S:Finset (Fin n)):
    (predPoly G S).eval (y:ℤ)=predNatural G y S := by
  unfold predPoly predNatural
  split_ifs with h
  · simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro v hv
    rw [Nat.cast_sub]
    exact ((Finset.card_filter_le _ _).trans (Finset.card_le_univ S)).trans (by simpa using hy)
  · simp

theorem coeffPoly_eval {n:ℕ}(G:Graph n)(y a:ℕ)(hy:n≤y):
    (coeffPoly G a).eval (y:ℤ)=coeffNatural G y a := by
  unfold coeffPoly coeffNatural
  change (Polynomial.evalRingHom (y:ℤ)) (∑S:Finset (Fin n),if n-S.card=a then predPoly G S else 0) = _
  rw [map_sum,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro S _
  split_ifs <;> simp [predPoly_eval G y hy]

theorem predPoly_degree {n:ℕ}(G:Graph n)(S:Finset (Fin n)):
    (predPoly G S).natDegree≤n := by
  by_cases h:loopfreeB G S=true
  · rw [predPoly,ite_eq_left h]
    calc
      _ ≤ ∑v∈S,(X-C (earlyNat G S v:ℤ)).natDegree := natDegree_prod_le _ _
      _ ≤ ∑_v∈S,1 := by
        apply Finset.sum_le_sum
        intro v _
        exact (natDegree_sub_le _ _).trans (by simp)
      _ = S.card := by simp
      _ ≤ n := by simpa using Finset.card_le_univ S
  · simp [predPoly,h]

theorem coeffPoly_degree {n:ℕ}(G:Graph n)(a:ℕ):
    (coeffPoly G a).natDegree≤n := by
  unfold coeffPoly
  apply natDegree_sum_le_of_forall_le
  intro S _
  split_ifs
  · exact predPoly_degree G S
  · simp

end Gerling
