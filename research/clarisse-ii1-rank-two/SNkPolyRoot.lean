module
public import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section
open Polynomial Finset Set
open scoped BigOperators Polynomial
namespace SchmidtTwo
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 500000

def CoeffNN (p:ℝ[X]):Prop:=∀n,0≤p.coeff n
theorem coeffNN_C (a:ℝ)(ha:0≤a):CoeffNN (C a):=by
  intro n
  cases n <;> simp [ha]
theorem coeffNN_mul {p q:ℝ[X]}(hp:CoeffNN p)(hq:CoeffNN q):CoeffNN (p*q):=by
  intro n
  rw [coeff_mul]
  exact sum_nonneg fun ij _=>mul_nonneg (hp ij.1) (hq ij.2)
theorem coeffNN_XsubC (r:ℝ)(hr:r≤0):CoeffNN (X-C r):=by
  intro n
  cases n with
  | zero => simp [hr]
  | succ n =>
    cases n with
    | zero=>simp
    | succ n=>
      have h:n+1+1≠1:=by omega
      simp [Polynomial.coeff_X,h]
theorem coeffNN_factors (s:Multiset ℝ)(hs:∀r∈s,r≤0):
    CoeffNN (s.map fun r=>X-C r).prod:=by
  induction s using Multiset.induction_on with
  | empty =>
    change CoeffNN (1:ℝ[X])
    simpa only [map_one] using coeffNN_C (1:ℝ) zero_le_one
  | cons r s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons]
    exact coeffNN_mul (coeffNN_XsubC _ (hs _ (Multiset.mem_cons_self _ _)))
      (ih fun r hr=>hs _ (Multiset.mem_cons.mpr (Or.inr hr)))
theorem split_coeffNN {p:ℝ[X]}(hp:p.Splits)(hl:0≤p.leadingCoeff)
    (hr:∀r∈p.roots,r≤0):CoeffNN p:=by
  rw [hp.eq_prod_roots]
  exact coeffNN_mul (coeffNN_C _ hl) (coeffNN_factors _ hr)
theorem coeffNN_eval_pos {p:ℝ[X]}(hp:CoeffNN p)(hl:0<p.leadingCoeff){x:ℝ}(hx:0<x):
    0<p.eval x:=by
  rw [Polynomial.eval_eq_sum_range]
  apply lt_of_lt_of_le _ (single_le_sum (s:=range (p.natDegree+1)) (f:=fun i=>p.coeff i*x^i)
      (fun i _=>mul_nonneg (hp i) (pow_nonneg hx.le _)) (mem_range.mpr (Nat.lt_succ_self _)))
  exact mul_pos hl (pow_pos hx _)
theorem split_eval_above {p:ℝ[X]}(hp:p.Splits)(hl:0≤p.leadingCoeff){x:ℝ}
    (hx:∀r∈p.roots,r≤x):0≤p.eval x:=by
  rw [hp.eval_eq_prod_roots]
  exact mul_nonneg hl (Multiset.prod_nonneg fun y hy=>by
    obtain ⟨r,hr,rfl⟩:=Multiset.mem_map.mp hy
    exact sub_nonneg.mpr (hx _ hr))
theorem split_eval_strict_above {p:ℝ[X]}(hp:p.Splits)(hl:0<p.leadingCoeff){x:ℝ}
    (hx:∀r∈p.roots,r<x):0<p.eval x:=by
  rw [hp.eval_eq_prod_roots]
  exact mul_pos hl (Multiset.prod_pos fun y hy=>by
    obtain ⟨r,hr,rfl⟩:=Multiset.mem_map.mp hy
    exact sub_pos.mpr (hx _ hr))
theorem split_derivative {p:ℝ[X]}(hp:p.Splits)(hd:0<p.natDegree):p.derivative.Splits:=by
  apply splits_iff_card_roots.mpr
  have eq:=splits_iff_card_roots.mp hp
  have lower:=Polynomial.card_roots_le_derivative p
  rw [eq] at lower
  have up:=Polynomial.card_roots' p.derivative
  rw [Polynomial.natDegree_derivative] at up ⊢
  omega
theorem derivative_lc_positive {p:ℝ[X]}(hl:0<p.leadingCoeff)(hd:0<p.natDegree):0<p.derivative.leadingCoeff:=by
  rw [Polynomial.leadingCoeff_derivative]
  exact mul_pos hl (by exact_mod_cast hd)
theorem iterate_split_lc {p:ℝ[X]}(hp:p.Splits)(hl:0<p.leadingCoeff)(r:ℕ)(hr:r≤p.natDegree):
    (Polynomial.derivative^[r] p).Splits ∧
      0<(Polynomial.derivative^[r] p).leadingCoeff ∧
      (Polynomial.derivative^[r] p).natDegree=p.natDegree-r:=by
  induction r with
  | zero => simpa using And.intro hp (And.intro hl (Eq.refl p.natDegree))
  | succ r ih =>
    obtain ⟨h1,h2,h3⟩:=ih (by omega)
    rw [Function.iterate_succ_apply']
    have h4:0<(Polynomial.derivative^[r] p).natDegree:=by omega
    refine ⟨split_derivative h1 h4,derivative_lc_positive h2 h4,?_⟩
    rw [Polynomial.natDegree_derivative,h3]
    omega
theorem derivative_positive_above_roots {p:ℝ[X]}(hp:p.Splits)(hl:0<p.leadingCoeff)
    (hd:0<p.natDegree){x:ℝ}(hx:∀r∈p.roots,r<x):0<p.derivative.eval x:=by
  have evalp:=split_eval_strict_above hp hl hx
  rw [hp.eval_derivative_eq_eval_mul_sum evalp.ne']
  apply mul_pos evalp
  have ne:p.roots≠0:=by
    intro h
    have c:=splits_iff_card_roots.mp hp
    rw [h] at c
    simp at c
    omega
  obtain ⟨r,hr⟩:=Multiset.exists_mem_of_ne_zero ne
  have hsum:1/(x-r)≤(p.roots.map fun z=>1/(x-z)).sum:=by
    apply Multiset.single_le_sum
    · intro y hy
      obtain ⟨u,hu,rfl⟩:=Multiset.mem_map.mp hy
      exact (one_div_pos.mpr (sub_pos.mpr (hx _ hu))).le
    · exact Multiset.mem_map_of_mem _ hr
  exact (one_div_pos.mpr (sub_pos.mpr (hx _ hr))).trans_le hsum

/-- At the last real critical point of a real-split polynomial with
positive leading coefficient, the polynomial's value is nonpositive. -/
theorem last_critical_nonpos {p:ℝ[X]}(hp:p.Splits)(hl:0<p.leadingCoeff)(hd:0<p.natDegree)
    {z:ℝ}(hz:p.derivative.IsRoot z)(hmax:∀u∈p.derivative.roots,u≤z):p.eval z≤0:=by
  have hroot:∃u∈p.roots,z≤u:=by
    by_contra! hn
    have h:=derivative_positive_above_roots hp hl hd hn
    exact h.ne' hz
  obtain ⟨u,hu,hzu⟩:=hroot
  have hP:p≠0:=fun e=>hl.ne' (by simp [e])
  have e:p.eval u=0:=(Polynomial.mem_roots hP).mp hu
  have dsplit:=split_derivative hp hd
  have dl:=derivative_lc_positive hl hd
  have mono:MonotoneOn (fun x:ℝ=>p.eval x) (Ici z):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ici z) p.continuous.continuousOn p.differentiableOn
    intro x hx
    rw [p.deriv]
    have hxz:z≤x:=interior_subset hx
    exact split_eval_above dsplit dl.le (fun r hr=>(hmax r hr).trans hxz)
  exact (mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hzu) hzu).trans_eq e

/-- Every new root of the derivative of a real-split polynomial is simple;
Rolle's cardinal inequality plus exact root counts proves this including
all multiplicities. -/
theorem repeated_critical_is_root {p:ℝ[X]}(hp:p.Splits)(hd:0<p.natDegree)
    (z:ℝ)(hz:2≤p.derivative.rootMultiplicity z):p.IsRoot z:=by
  classical
  by_contra hn
  have dp0:p.derivative≠0:=Polynomial.derivative_ne_zero.mpr (by omega)
  let A:=p.roots.toFinset
  let B:=p.derivative.roots.toFinset\A
  have zB:z∈B:=by
    apply Finset.mem_sdiff.mpr
    refine ⟨Multiset.mem_toFinset.mpr ?_,?_⟩
    · rw [←Multiset.count_pos,Polynomial.count_roots]
      omega
    · intro h
      have h0:p≠0:=fun e=>by rw [e,Polynomial.natDegree_zero] at hd;omega
      exact hn ((Polynomial.mem_roots h0).mp (Multiset.mem_toFinset.mp h))
  have oldCount:(∑r∈A,(p.rootMultiplicity r-1))+A.card=p.roots.card:=by
    calc
      _=∑r∈A,(p.rootMultiplicity r-1+1):=by simp [Finset.sum_add_distrib]
      _=∑r∈A,p.rootMultiplicity r:=by
        apply sum_congr rfl;intro r hr
        have h:0<p.rootMultiplicity r:=by rw [←Polynomial.count_roots];exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hr)
        omega
      _=p.roots.card:=by
        unfold A
        simp only [←Polynomial.count_roots,Multiset.toFinset_sum_count_eq]
  have oldLow:(∑r∈A,(p.rootMultiplicity r-1))≤∑r∈A,p.derivative.rootMultiplicity r:=
    sum_le_sum fun r _=>Polynomial.rootMultiplicity_sub_one_le_derivative_rootMultiplicity _ _
  have newLow:B.card+1≤∑r∈B,p.derivative.rootMultiplicity r:=by
    rw [←Finset.sum_erase_add B (fun r=>p.derivative.rootMultiplicity r) zB]
    have le:(B.erase z).card≤∑r∈B.erase z,p.derivative.rootMultiplicity r:=by
      rw [Finset.card_eq_sum_ones]
      apply sum_le_sum;intro r hr
      have e:0<p.derivative.rootMultiplicity r:=by
        rw [←Polynomial.count_roots]
        exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (Finset.mem_sdiff.mp (mem_of_mem_erase hr)).1)
      omega
    rw [Finset.card_erase_of_mem zB] at le
    omega
  have rootsEq:(∑r∈A,p.derivative.rootMultiplicity r)+(∑r∈B,p.derivative.rootMultiplicity r)=p.derivative.roots.card:=by
    simp only [←Polynomial.count_roots]
    rw [←Finset.sum_union]
    · unfold A B
      rw [Finset.union_sdiff_self_eq_union,←Multiset.toFinset_sum_count_eq,←Finset.sum_subset Finset.subset_union_right]
      intro r _ hr
      simpa only [Multiset.mem_toFinset,Multiset.count_eq_zero] using hr
    · exact Finset.disjoint_sdiff
  have rolle: A.card≤B.card+1:=Polynomial.card_roots_toFinset_le_card_roots_derivative_sdiff_roots_succ p
  have pcard:=splits_iff_card_roots.mp hp
  have dcard:=splits_iff_card_roots.mp (split_derivative hp hd)
  rw [Polynomial.natDegree_derivative] at dcard
  omega
theorem repeated_critical_multiplicity {p:ℝ[X]}(hp:p.Splits)(hd:0<p.natDegree)
    (z:ℝ)(hz:2≤p.derivative.rootMultiplicity z):
    p.rootMultiplicity z=p.derivative.rootMultiplicity z+1:=by
  have e:=Polynomial.derivative_rootMultiplicity_of_root (repeated_critical_is_root hp hd z hz)
  omega
#print axioms last_critical_nonpos
#print axioms repeated_critical_multiplicity
end
end SchmidtTwo
