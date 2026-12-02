module

public import NaturalHockey
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

-- These six options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Pancake
open scoped BigOperators ComplexConjugate ComplexOrder
open Finset Polynomial Matrix Complex
noncomputable section
set_option maxHeartbeats 1500000

theorem eq_poly_of_fin_eval {n:ℕ}{P Q:Polynomial ℂ}
    (hP:P.natDegree< n)(hQ:Q.natDegree< n)(he:∀i:Fin n,P.eval (i.val:ℂ)=Q.eval (i.val:ℂ)):P=Q:=by
  by_contra! h
  let R:=P-Q
  have hR:R≠0:=sub_ne_zero.mpr h
  have hdeg:R.natDegree< n:=(natDegree_sub_le P Q).trans_lt (max_lt hP hQ)
  let T:Finset ℂ:=univ.image (fun i:Fin n=>(i.val:ℂ))
  have hcard:T.card=n:=by
    unfold T
    rw [card_image_of_injective]
    · simp
    · intro i j hh
      apply Fin.ext
      change (i.val:ℂ)=(j.val:ℂ) at hh
      exact_mod_cast hh
  have hsub:T⊆R.roots.toFinset:=by
    intro z hz
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hz
    rw [Multiset.mem_toFinset,mem_roots hR,Polynomial.IsRoot]
    simp [R,he i]
  have h1:=card_le_card hsub
  have h2:=Multiset.toFinset_card_le R.roots
  have h3:=card_roots' R
  omega

theorem weighted_eigen_exact {n:ℕ}(x:Fin n→ℂ)(hx:x≠0)(lam:ℂ)
    (he:∀i:Fin n,∑ j:Fin n,(if n-1≤ i.val+ j.val then x j else 0)=
       lam*((i.val+ 1:ℕ):ℂ)*x i):
    ∃ k:Fin n,lam=(-1:ℂ)^k.val/((k.val+ 1:ℕ):ℂ):=by
  obtain ⟨a,ha⟩:=reverse_basis_span x
  have hn:0< n:=by
    by_contra! h
    apply hx
    funext i
    have hi:=i.isLt
    omega
  let P:Polynomial ℂ:=∑ k:Fin n,C (a k)*revPoly n k.val
  let Q:Polynomial ℂ:=∑ k:Fin n,C (a k/((k.val+ 1:ℕ):ℂ))*bPoly k.val
  have hP (i:Fin n):P.eval (i.val:ℂ)=x i:=by
    simp only [P,eval_finsetSum,eval_mul,eval_C,revPoly_eval]
    exact (ha i).symm
  have hQ (i:Fin n):Q.eval (i.val:ℂ)=lam*x i:=by
    have h:=he i
    conv_lhs at h =>
      arg 2
      ext j
      rw [ha j]
    have hs:∑ j:Fin n,(if n-1≤ i.val+ j.val then ∑ k:Fin n,a k*((n-1-j.val).choose k.val:ℂ) else 0)=
      ∑ k:Fin n,a k*((i.val+ 1).choose (k.val+ 1):ℂ):=by
      have hh (j:Fin n):
          (if n-1≤ i.val+ j.val then ∑ k:Fin n,a k*((n-1-j.val).choose k.val:ℂ) else 0)=
            ∑ k:Fin n,a k*(if n-1≤ i.val+ j.val then ((n-1-j.val).choose k.val:ℂ) else 0):=by
        split_ifs <;> simp
      simp_rw [hh]
      rw [sum_comm]
      simp_rw [←mul_sum,tail_hockey]
    rw [hs] at h
    have hi:(i.val+ 1:ℂ)≠0:=by exact_mod_cast Nat.succ_ne_zero i.val
    apply (mul_left_cancel₀ hi)
    simp only [Q,eval_finsetSum,eval_mul,eval_C,bPoly_eval,mul_sum]
    have h' : (i.val+1:ℂ)*(lam*x i)=∑ k:Fin n,a k*((i.val+1).choose (k.val+1):ℂ) := by
      rw [h]
      push_cast
      ring
    rw [h']
    apply sum_congr rfl
    intro k _
    have hk:((k.val+ 1:ℕ):ℂ)≠0:=by exact_mod_cast Nat.succ_ne_zero k.val
    have hm:=congrArg (fun z:ℕ=>(z:ℂ)) (hockey_mul i.val k.val)
    push_cast at hm
    field_simp [hk]
    push_cast
    linear_combination a k * hm
  have hPd:P.natDegree< n:=by
    apply Nat.lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ (n:=n-1) _ _) (by omega)
    intro k _
    exact (natDegree_C_mul_le _ _).trans (by rw [revPoly_degree];have h:=k.isLt;omega)
  have hQd:Q.natDegree< n:=by
    apply Nat.lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ (n:=n-1) _ _) (by omega)
    intro k _
    exact (natDegree_C_mul_le _ _).trans (by rw [bPoly_natDegree];have h:=k.isLt;omega)
  have hPQ:C lam*P=Q:=eq_poly_of_fin_eval ((natDegree_C_mul_le _ _).trans_lt hPd) hQd
    (by intro i; simp [hP i,hQ i])
  let K:Finset (Fin n):=univ.filter (fun k=>a k≠0)
  have hK:K.Nonempty:=by
    by_contra! hh
    have hz:∀k,a k=0:=by
      intro k
      by_contra! hne
      have hm:k∈K:=mem_filter.mpr ⟨mem_univ _,hne⟩
      rw [hh] at hm
      simp at hm
    apply hx
    funext i
    simp [ha i,hz]
  let k:=K.max' hK
  have hkm:k∈K:=max'_mem _ _
  have hak:a k≠0:=(mem_filter.mp hkm).2
  have hgt (j:Fin n)(hj:k< j):a j=0:=by
    by_contra! hne
    have hjm:j∈K:=mem_filter.mpr ⟨mem_univ _,hne⟩
    exact (not_lt_of_ge (le_max' _ _ hjm)) hj
  have hPc:P.coeff k.val=a k*(k.val.factorial:ℂ)⁻¹*(-1:ℂ)^k.val:=by
    unfold P
    rw [Polynomial.finsetSum_coeff]
    simp_rw [coeff_C_mul]
    rw [sum_eq_single k]
    · have hc:(revPoly n k.val).coeff k.val=(revPoly n k.val).leadingCoeff := by
        simpa only [revPoly_degree] using coeff_natDegree (p:=revPoly n k.val)
      rw [hc,revPoly_lc]
      ring
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with hlt|hlt
      · rw [coeff_eq_zero_of_natDegree_lt (by rw [revPoly_degree];exact hlt),mul_zero]
      · rw [hgt j hlt,zero_mul]
    · simp
  have hQc:Q.coeff k.val=(a k/((k.val+ 1:ℕ):ℂ))*(k.val.factorial:ℂ)⁻¹:=by
    unfold Q
    rw [Polynomial.finsetSum_coeff]
    simp_rw [coeff_C_mul]
    rw [sum_eq_single k]
    · have hc:(bPoly k.val).coeff k.val=(bPoly k.val).leadingCoeff := by
        simpa only [bPoly_natDegree] using coeff_natDegree (p:=bPoly k.val)
      rw [hc,bPoly_leadingCoeff]
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with hlt|hlt
      · rw [coeff_eq_zero_of_natDegree_lt (by rw [bPoly_natDegree];exact hlt),mul_zero]
      · rw [hgt j hlt,zero_div,zero_mul]
    · simp
  have hcoeff:=congrArg (fun p:Polynomial ℂ=>p.coeff k.val) hPQ
  rw [coeff_C_mul,hPc,hQc] at hcoeff
  have hf:(k.val.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero k.val
  have hk1:((k.val+ 1:ℕ):ℂ)≠0:=by exact_mod_cast Nat.succ_ne_zero k.val
  have hsign:((-1:ℂ)^k.val)^2=1:=by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
  refine ⟨k,?_⟩
  field_simp [hf,hk1,hak] at hcoeff ⊢
  linear_combination ((-1:ℂ)^k.val) * hcoeff - (lam*((k.val+1:ℕ):ℂ))*hsign

#print axioms weighted_eigen_exact
end
end Pancake
