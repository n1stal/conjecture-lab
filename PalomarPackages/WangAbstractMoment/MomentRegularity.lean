module
public import MomentOptimizer
public import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public section
namespace WangMomentSharp
open Set Finset Polynomial
noncomputable section
set_option linter.unusedSectionVars false
variable {I:Type*} [Fintype I] [DecidableEq I]

theorem moment_poly_zero (k:ℕ)(x:I→ℝ)
    (hm:∀j:Fin k,∑i,x i^(2*j.val+3)=0)
    (p:ℝ[X])(hp:p.natDegree<k):
    ∑i,x i^3*p.eval (x i^2)=0:=by
  have H(i:I):x i^3*p.eval (x i^2)=
      ∑j∈range k,p.coeff j*x i^(2*j+3):=by
    rw [eval_eq_sum_range' hp,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [←pow_mul,pow_add]
    ring
  simp_rw [H]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  rw [←Finset.mul_sum,hm ⟨j,mem_range.mp hj⟩,mul_zero]

def nonzeroSquares (x:I→ℝ):Finset ℝ:= (univ.filter (fun i=>x i≠0)).image (fun i=>x i^2)

def freeSquares (x:I→ℝ):Finset ℝ:= (univ.filter (fun i=>x i≠0 ∧ -1<x i)).image (fun i=>x i^2)

lemma nonzeroSquares_mem (x:I→ℝ)(z:ℝ):
    z∈nonzeroSquares x↔∃i:I,x i≠0 ∧ x i^2=z:=by
  simp [nonzeroSquares]

lemma freeSquares_mem (x:I→ℝ)(z:ℝ):
    z∈freeSquares x↔∃i:I,x i≠0 ∧ -1<x i ∧ x i^2=z:=by
  simp [freeSquares,and_assoc]

theorem feasible_support_squares_lower {k:ℕ}{τ:I}{x:I→ℝ}
    (hx:MomentFeasible k τ x)(ht:∀i,x i≤x τ)(ha:1<x τ):
    k+1≤(nonzeroSquares x).card:=by
  classical
  let S:= (nonzeroSquares x).erase (x τ^2)
  have he:x τ^2∈nonzeroSquares x:=(nonzeroSquares_mem x _).mpr ⟨τ,by linarith,rfl⟩
  by_contra! hbig
  have hS:S.card<k:=by
    dsimp [S]
    rw [card_erase_of_mem he]
    have hposcard:0<(nonzeroSquares x).card:=Finset.card_pos.mpr ⟨_,he⟩
    omega
  let p:ℝ[X]:=∏z∈S,(X-C z)
  have hdeg:p.natDegree=S.card:=by
    dsimp [p]
    rw [natDegree_prod_of_monic _ _ (fun i _=>monic_X_sub_C _)]
    simp
  have hmp:=moment_poly_zero k x hx.2.2.2 p (by rwa [hdeg])
  have hmaxsq(i:I):x i^2≤x τ^2:=by
    have hn:-x τ≤x i:=by linarith [hx.1 i]
    have hh:=mul_nonneg (sub_nonneg.mpr (ht i)) (by linarith [hn] : 0≤x τ+x i)
    nlinarith
  have hpos:p.eval (x τ^2)>0:=by
    dsimp[p]
    rw [eval_prod]
    apply Finset.prod_pos
    intro z hz
    rw [eval_sub,eval_X,eval_C]
    have hz':z∈nonzeroSquares x:=(mem_erase.mp hz).2
    obtain ⟨i,hi,hzi⟩:=(nonzeroSquares_mem x z).mp hz'
    have hne:z≠x τ^2:=(mem_erase.mp hz).1
    have hle:z≤x τ^2:=hzi ▸ hmaxsq i
    exact sub_pos.mpr (lt_of_le_of_ne hle hne)
  have hnon(i:I):0≤x i^3*p.eval (x i^2):=by
    by_cases h0:x i=0
    · simp [h0]
    by_cases hs:x i^2=x τ^2
    · have hi:x i=x τ:=by
        have hv: x i=x τ ∨ x i= -x τ:= (sq_eq_sq_iff_eq_or_eq_neg).mp hs
        rcases hv with h|h
        · exact h
        · linarith [hx.1 i]
      rw [hi]
      positivity
    · have hz:x i^2∈S:=mem_erase.mpr ⟨hs,(nonzeroSquares_mem x _).mpr ⟨i,h0,rfl⟩⟩
      have hpz:p.eval (x i^2)=0:=by
        dsimp[p]
        rw [eval_prod]
        apply Finset.prod_eq_zero hz
        simp
      rw [hpz,mul_zero]
  have htpos:0<x τ^3*p.eval (x τ^2):=mul_pos (pow_pos (by linarith) _) hpos
  have hsum:0<∑i,x i^3*p.eval (x i^2):=
    lt_of_lt_of_le htpos (single_le_sum (fun i _=>hnon i) (mem_univ τ))
  linarith

theorem free_squares_lower {k:ℕ}{τ:I}{x:I→ℝ}
    (hx:MomentFeasible k τ x)(ht:∀i,x i≤x τ)(ha:1<x τ):
    k≤(freeSquares x).card:=by
  classical
  have hsub:nonzeroSquares x⊆insert 1 (freeSquares x):=by
    intro z hz
    obtain ⟨i,hi,rfl⟩:=(nonzeroSquares_mem x z).mp hz
    by_cases h:x i=-1
    · simp [h]
    · exact mem_insert_of_mem ((freeSquares_mem x _).mpr ⟨i,hi,lt_of_le_of_ne (hx.1 i) (Ne.symm h),rfl⟩)
  have hbig:=feasible_support_squares_lower hx ht ha
  have hle:=Finset.card_le_card hsub
  have hc:=Finset.card_insert_le 1 (freeSquares x)
  omega

/-- An actual set of k free nonzero coordinates with distinct squares. -/
theorem exists_momentPivots {k:ℕ}{τ:I}{x:I→ℝ}
    (hx:MomentFeasible k τ x)(ht:∀i,x i≤x τ)(ha:1<x τ):
    ∃p:Fin k→I,Function.Injective p ∧
      (∀j,x (p j)≠0 ∧ -1<x (p j)) ∧ Function.Injective (fun j=>x (p j)^2):=by
  classical
  obtain ⟨S,hS,hc⟩:=Finset.exists_subset_card_eq (free_squares_lower hx ht ha)
  let e:Fin k≃↥(S:Set ℝ):=Fintype.equivOfCardEq (by simpa using hc.symm)
  have H(j:Fin k):∃i:I,x i≠0∧-1<x i∧x i^2=(e j).val:=
    (freeSquares_mem x _).mp (hS (e j).property)
  choose p hp0 hp1 hp2 using H
  have hinj:Function.Injective (fun j=>x (p j)^2):=by
    intro i j h
    apply e.injective
    apply Subtype.ext
    rw [←hp2 i,←hp2 j]
    exact h
  exact ⟨p,fun _ _ h=>hinj (congrArg (fun i=>x i^2) h),fun j=>⟨hp0 j,hp1 j⟩,hinj⟩

#print axioms feasible_support_squares_lower
#print axioms exists_momentPivots
end
end WangMomentSharp
