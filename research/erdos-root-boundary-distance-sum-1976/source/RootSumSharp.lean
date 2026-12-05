module
public import RootSumLower
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
noncomputable section
namespace Erdos1976RootSum
open Real Metric Set Polynomial Finset
open scoped BigOperators Classical

/-- Arbitrary actual monic complex polynomial may be expressed in the
root-list model with occurrences, without a distinct-root premise. -/
theorem rootPolynomial_repr {n : ℕ} {P : ℂ[X]} (hm : P.Monic) (hd : P.natDegree=n) :
    ∃ a : Fin n→ℂ,rootPolynomial a=P := by
  have hs : P.Splits := IsAlgClosed.splits P
  let L := P.roots.toList
  have hL : L.length=n := by
    dsimp [L]
    rw [Multiset.length_toList,←hs.natDegree_eq_card_roots,hd]
  let a : Fin n→ℂ := fun i=>L.get (Fin.cast hL.symm i)
  have hOf : List.ofFn a=L := by
    rw [←List.ofFn_get L,List.ofFn_congr hL]
  refine ⟨a,?_⟩
  unfold rootPolynomial
  rw [←Fin.prod_ofFn]
  change (List.ofFn ((fun z : ℂ => X - C z) ∘ a)).prod = P
  rw [←List.map_ofFn,hOf]
  dsimp [L]
  rw [Multiset.prod_map_toList,←hs.eq_prod_roots_of_monic hm]

private theorem unit_pow_difference_bound (z a : ℂ) (ha : ‖a‖=1) (n : ℕ) :
    ‖z^n-a^n‖≤(1+‖z-a‖)^n-1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let d := ‖z-a‖
    have hd : 0≤d := norm_nonneg _
    have hz : ‖z‖≤1+d := by
      have he : z=z-a+a := by ring
      rw [he]
      exact (norm_add_le _ _).trans_eq (by rw [ha]; dsimp [d]; ring)
    have he : z^(n+1)-a^(n+1)=(z^n-a^n)*z+a^n*(z-a) := by
      rw [pow_succ,pow_succ]
      ring
    rw [he]
    have hb : 0≤(1+d)^n-1 := sub_nonneg.mpr
      (by simpa using pow_le_pow_left₀ (show (0:ℝ)≤1 by norm_num) (show 1≤1+d by linarith) n)
    calc
      _ ≤ ‖(z^n-a^n)*z‖+‖a^n*(z-a)‖ := norm_add_le _ _
      _ ≤ ((1+d)^n-1)*(1+d)+d := by
        rw [norm_mul,norm_mul,norm_pow,ha,one_pow,one_mul]
        exact add_le_add (mul_le_mul ih hz (norm_nonneg _) hb) le_rfl
      _ = _ := by rw [pow_succ]; dsimp [d]; ring

theorem sharpRadius_power {n : ℕ} (hn : 0<n) {t : ℝ} (ht : 0<t) :
    (1+sharpRadius n t)^n=1+t := by
  unfold sharpRadius
  rw [show 1+(exp (log (1+t)/(n:ℝ))-1)=exp (log (1+t)/(n:ℝ)) by ring,
    ←Real.exp_nat_mul]
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast (ne_of_gt hn)
  rw [show (n:ℝ)*(log (1+t)/(n:ℝ))=log (1+t) by field_simp [hn0],
    Real.exp_log (by linarith : 0<1+t)]

/-- Exact root-level distance for actual regular polygon polynomials. -/
theorem regular_polygon_root_distance {n : ℕ} (hn : 0<n) (a : Fin n→ℂ)
    {c : ℂ} (hc : ‖c‖=1) (hP : rootPolynomial a=X^n-C c)
    {t : ℝ} (ht : 0<t) (i : Fin n) :
    rootLevelDistance a t i=sharpRadius n t := by
  have hai : (a i)^n=c := by
    have h := rootPolynomial_eval_root a i
    rw [hP] at h
    simpa [sub_eq_zero] using h
  have hnormpow : ‖a i‖^n=1 := by rw [←norm_pow,hai,hc]
  have hunit : ‖a i‖=1 := by
    apply le_antisymm
    · apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (ne_of_gt hn)).mp
      simpa using hnormpow.le
    · apply (pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) (ne_of_gt hn)).mp
      simpa using hnormpow.ge
  let δ := sharpRadius n t
  let q := 1+δ
  have hδ : 0<δ := sharpRadius_pos hn ht
  have hq : 0<q := by dsimp [q]; linarith
  have hqpow : q^n=1+t := sharpRadius_power hn ht
  have hnE := modulusLevel_nonempty (P:=rootPolynomial a) (by simpa using hn) ht.le
  have hlo : δ≤rootLevelDistance a t i := by
    apply (Metric.le_infDist hnE).mpr
    intro z hz
    change ‖(rootPolynomial a).eval z‖=t at hz
    rw [hP,eval_sub,eval_pow,eval_X,eval_C,←hai] at hz
    have h := unit_pow_difference_bound z (a i) hunit n
    rw [hz] at h
    have hq' : q^n≤(1+‖z-a i‖)^n := by rw [hqpow]; linarith
    have hh := (pow_le_pow_iff_left₀ hq.le (by positivity) (ne_of_gt hn)).mp hq'
    rw [dist_comm,dist_eq_norm]
    dsimp [q] at hh
    linarith
  let z : ℂ := (q:ℂ)*a i
  have hz : z∈modulusLevel (rootPolynomial a) t := by
    change ‖(rootPolynomial a).eval z‖=t
    rw [hP,eval_sub,eval_pow,eval_X,eval_C]
    dsimp [z]
    rw [mul_pow,hai,←Complex.ofReal_pow,hqpow]
    have he : ((↑(1+t):ℂ)*c-c)=(t:ℂ)*c := by push_cast; ring
    rw [he,norm_mul,Complex.norm_of_nonneg ht.le,hc,mul_one]
  have hdist : dist (a i) z=δ := by
    rw [dist_comm,dist_eq_norm]
    dsimp [z]
    have he : (q:ℂ)*a i-a i=(δ:ℂ)*a i := by dsimp [q]; push_cast; ring
    rw [he,norm_mul,Complex.norm_of_nonneg hδ.le,hunit,mul_one]
  have hhi := Metric.infDist_le_dist_of_mem (x:=a i) hz
  rw [hdist] at hhi
  exact le_antisymm hhi hlo

/-- Sharp attainment for every positive degree and level. -/
theorem root_boundary_sum_attained {n : ℕ} (hn : 0<n) {t : ℝ} (ht : 0<t) :
    ∃ a : Fin n→ℂ,(∀i,‖a i‖≤1) ∧ rootPolynomial a=X^n-C (1:ℂ) ∧
      (∑i,rootLevelDistance a t i)=(n:ℝ)*((1+t)^(1/(n:ℝ))-1) := by
  let P : ℂ[X] := X^n-C 1
  have hm : P.Monic := monic_X_pow_sub_C _ (ne_of_gt hn)
  have hd : P.natDegree=n := natDegree_X_pow_sub_C _
  obtain ⟨a,hP⟩ := rootPolynomial_repr hm hd
  have hunit (i : Fin n) : ‖a i‖≤1 := by
    have he := rootPolynomial_eval_root a i
    rw [hP] at he
    have hp : (a i)^n=1 := by simpa [P,sub_eq_zero] using he
    have hpow : ‖a i‖^n=1 := by rw [←norm_pow,hp,norm_one]
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (ne_of_gt hn)).mp
    simpa using hpow.le
  refine ⟨a,hunit,hP,?_⟩
  simp_rw [regular_polygon_root_distance hn a (by norm_num : ‖(1:ℂ)‖=1) hP ht,
    sharpRadius_eq_rpow n ht]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

#print axioms root_boundary_sum_attained

end Erdos1976RootSum
