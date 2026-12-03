module
public import SNkStrictGamma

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
set_option maxHeartbeats 900000
variable {K:Type*}[DecidableEq K]

theorem multiset_esymm_nonneg {u:Multiset ℝ}(h:∀x∈u,0≤x)(j:ℕ):
    0≤u.esymm j:=by
  unfold Multiset.esymm
  apply Multiset.sum_nonneg
  intro a ha
  obtain ⟨v,hv,rfl⟩:=Multiset.mem_map.mp ha
  exact Multiset.prod_nonneg (fun x hx=>h x (Multiset.mem_of_le (Multiset.mem_powersetCard.mp hv).1 hx))

theorem multiset_esymm_one (u:Multiset ℝ):u.esymm 1=u.sum:=by
  simp [Multiset.esymm,Multiset.powersetCard_one,Multiset.map_map]

theorem multiset_esymm_cons (x:ℝ)(u:Multiset ℝ)(j:ℕ):
    (x::ₘu).esymm (j+1)=u.esymm (j+1)+x*u.esymm j:=by
  unfold Multiset.esymm
  rw [Multiset.powersetCard_cons,Multiset.map_add,Multiset.sum_add]
  simp only [Multiset.map_map,Function.comp_apply,Multiset.prod_cons]
  rw [←Multiset.sum_map_mul_left]

theorem multiset_esymm_ratio {u:Multiset ℝ}(h:∀x∈u,0≤x)(j:ℕ):
    u.esymm (j+1)≤u.sum*u.esymm j:=by
  induction u using Multiset.induction_on with
  | empty =>
    rw [Multiset.esymm_of_card_lt (by simp : (0:Multiset ℝ).card<j+1)]
    simp
  | cons x u ih =>
    have hx:0≤x:=h _ (Multiset.mem_cons_self _ _)
    have hu:∀a∈u,0≤a:=fun a ha=>h _ (Multiset.mem_cons.mpr (Or.inr ha))
    have hsum:0≤u.sum:=Multiset.sum_nonneg hu
    cases j with
    | zero=>simp [multiset_esymm_one]
    | succ j =>
      rw [multiset_esymm_cons,multiset_esymm_cons,Multiset.sum_cons]
      have e:=ih hu
      have hp:=multiset_esymm_nonneg hu j
      calc
        _≤u.sum*u.esymm (j+1)+x*u.esymm (j+1):=
          add_le_add_left e _
        _=(x+u.sum)*u.esymm (j+1):=by ring
        _≤(x+u.sum)*(u.esymm (j+1)+x*u.esymm j):=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hx hp)) (add_nonneg hx hsum)

theorem gamma_coefficient_ratio {k j:ℕ}{s:Finset K}{l:K→ℝ}
    (hc:k≤s.card)(hj:j<k)(h:gamma k s l):
    elementary s l (j+1)≤(k:ℝ)*elementary s l 1*elementary s l j:=by
  let N:=s.card
  let r:=N-k
  let P:=Polynomial.derivative^[r] (ppoly s l)
  let d(i:ℕ):ℝ:=((N-i).descFactorial r:ℝ)
  have kn:1≤k:=by omega
  have nk:k≤N:=hc
  have Np:0<N:=by omega
  have rp:r≤N:=Nat.sub_le _ _
  obtain ⟨Ps,Pl,Pd⟩:=iterate_split_lc (ppoly_split s l) (ppoly_lc s l) r (by rw [ppoly_degree];exact rp)
  have pd:P.natDegree=k:=by change (Polynomial.derivative^[r] (ppoly s l)).natDegree=k;rw [Pd,ppoly_degree];unfold r N at *;omega
  have pNN:CoeffNN P:=gamma_derivative_coeff hc h
  have Pnz:P≠0:=fun e=>Pl.ne' (by change P.leadingCoeff=0;rw [e];simp)
  have nr:∀a∈P.roots,a≤0:=by
    intro a ha
    by_contra! hp
    exact (coeffNN_eval_pos pNN Pl hp).ne' ((Polynomial.mem_roots Pnz).mp ha)
  let u:=P.roots.map Neg.neg
  have hu:∀a∈u,0≤a:=by
    intro a ha
    obtain ⟨b,hb,rfl⟩:=Multiset.mem_map.mp ha
    exact neg_nonneg.mpr (nr _ hb)
  have dp(i:ℕ)(hi:i≤k):0<d i:=by
    unfold d
    exact_mod_cast (Nat.descFactorial_pos.mpr (by unfold r;omega :r≤N-i))
  have dc(i:ℕ)(hi:i≤k):P.coeff (k-i)=d i*elementary s l i:=by
    unfold P d
    rw [coeff_iterate_derivative,show k-i+r=N-i by unfold r;omega,
      show N-i=s.card-i by rfl,ppoly_coeff s l (hi.trans hc),nsmul_eq_mul]
  have lc:P.leadingCoeff=d 0:=by
    rw [←coeff_natDegree,pd]
    simpa [elementary_zero] using dc 0 (Nat.zero_le k)
  have ve(i:ℕ)(hi:i≤k):d i*elementary s l i=d 0*u.esymm i:=by
    rw [←dc i hi,Polynomial.coeff_eq_esymm_roots_of_splits Ps (by rw [pd];omega),pd,
      show k-(k-i)=i by omega,lc]
    unfold u
    rw [Multiset.esymm_neg]
    ring
  have dr(i:ℕ)(hi:i<k):((k-i:ℕ):ℝ)*d i=((N-i:ℕ):ℝ)*d (i+1):=by
    have p:0<N-i:=by omega
    have e:=Nat.succ_descFactorial (N-i-1) r
    rw [show N-i-1+1=N-i by omega,show N-i-1=N-(i+1) by omega,
      show N-i-r=k-i by unfold r;omega] at e
    unfold d
    exact_mod_cast e
  have d1:d 1/d 0=(k:ℝ)/(N:ℝ):=by
    have e:=dr 0 (by omega)
    simp at e
    apply (div_eq_div_iff (dp 0 (by omega)).ne' (by exact_mod_cast Np.ne')).mpr
    linarith
  have dj:d j/d (j+1)=((N-j:ℕ):ℝ)/((k-j:ℕ):ℝ):=by
    apply (div_eq_div_iff (dp _ (by omega)).ne' (by exact_mod_cast (show k-j≠0 by omega))).mpr
    rw [mul_comm (d j)]
    exact dr j hj
  have ep(i:ℕ)(hi:i≤k):u.esymm i=(d i/d 0)*elementary s l i:=by
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff (dp 0 (by omega)).ne').mpr
    linarith only [ve i hi]
  have ep'(i:ℕ)(hi:i≤k):elementary s l i=(d 0/d i)*u.esymm i:=by
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff (dp i hi).ne').mpr
    linarith only [ve i hi]
  have ratio:(d 1/d 0)*(d j/d (j+1))≤(k:ℝ):=by
    rw [d1,dj]
    have hN:0<(N:ℝ):=by exact_mod_cast Np
    have hK:1≤((k-j:ℕ):ℝ):=by exact_mod_cast (show 1≤k-j by omega)
    have q:((N-j:ℕ):ℝ)/((k-j:ℕ):ℝ)≤(N:ℝ):=by
      apply (div_le_iff₀ (by linarith)).mpr
      have hnj:((N-j:ℕ):ℝ)≤(N:ℝ):=by exact_mod_cast Nat.sub_le N j
      exact hnj.trans (le_mul_of_one_le_right hN.le hK)
    calc
      _≤(k:ℝ)/(N:ℝ)*(N:ℝ):=mul_le_mul_of_nonneg_left q (by positivity)
      _=(k:ℝ):=div_mul_cancel₀ _ hN.ne'
  have e:=multiset_esymm_ratio hu j
  rw [←multiset_esymm_one] at e
  calc
    elementary s l (j+1)=(d 0/d (j+1))*u.esymm (j+1):=ep' _ (by omega)
    _≤(d 0/d (j+1))*(u.esymm 1*u.esymm j):=mul_le_mul_of_nonneg_left e (div_nonneg (dp 0 (by omega)).le (dp _ (by omega)).le)
    _=(d 1/d 0)*(d j/d (j+1))*(elementary s l 1*elementary s l j):=by
      rw [ep 1 kn,ep j hj.le]
      field_simp [(dp 0 (by omega)).ne',(dp (j+1) (by omega)).ne'] <;> ring
    _≤(k:ℝ)*(elementary s l 1*elementary s l j):=
      mul_le_mul_of_nonneg_right ratio (mul_nonneg (h 1 kn) (h j hj.le))
    _=_:=by ring
#print axioms gamma_coefficient_ratio
end
end SchmidtTwo
