module
public import SNkPolyRoot
public import SNkGammaAlgebra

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
set_option maxHeartbeats 700000
variable {K:Type*}[DecidableEq K]
theorem ppoly_monic (s:Finset K)(l:K→ℝ):(ppoly s l).Monic:=
  monic_prod_of_monic _ _ (fun i _=>monic_X_add_C _)
theorem ppoly_split (s:Finset K)(l:K→ℝ):(ppoly s l).Splits:=
  Splits.prod (fun i _=>Splits.X_add_C _)
theorem ppoly_degree (s:Finset K)(l:K→ℝ):(ppoly s l).natDegree=s.card:=by
  unfold ppoly
  rw [natDegree_prod_of_monic s _ (fun i _=>monic_X_add_C _)]
  simp [natDegree_X_add_C]
theorem ppoly_lc (s:Finset K)(l:K→ℝ):0<(ppoly s l).leadingCoeff:=by
  rw [(ppoly_monic s l).leadingCoeff];norm_num
theorem gamma_derivative_coeff {k:ℕ}{s:Finset K}{l:K→ℝ}(hk:k≤s.card)(h:gamma k s l):
    CoeffNN (Polynomial.derivative^[s.card-k] (ppoly s l)):=by
  intro n
  rw [coeff_iterate_derivative]
  by_cases hn:n+(s.card-k)≤s.card
  · have eq: (ppoly s l).coeff (n+(s.card-k))=elementary s l (s.card-(n+(s.card-k))):=by
      have e:=ppoly_coeff s l (j:=s.card-(n+(s.card-k))) (Nat.sub_le _ _)
      rw [show s.card-(s.card-(n+(s.card-k)))=n+(s.card-k) by omega] at e
      exact e
    rw [eq,nsmul_eq_mul]
    exact mul_nonneg (by positivity) (h _ (by omega))
  · have eq:(ppoly s l).coeff (n+(s.card-k))=0:=
      coeff_eq_zero_of_natDegree_lt (by rw [ppoly_degree];omega)
    simp [eq]
theorem derivative_coeff_recover {k:ℕ}{s:Finset K}{l:K→ℝ}(hk:k≤s.card)
    (h:CoeffNN (Polynomial.derivative^[s.card-k] (ppoly s l))):gamma k s l:=by
  intro j hj
  have hnj:k-j+(s.card-k)=s.card-j:=by omega
  have hs:=h (k-j)
  rw [coeff_iterate_derivative,hnj,ppoly_coeff s l (hj.trans hk),nsmul_eq_mul] at hs
  have pos:0<((s.card-j).descFactorial (s.card-k):ℝ):=by
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : s.card-k≤s.card-j))
  exact nonneg_of_mul_nonneg_right hs pos

theorem iter_deriv_add (r:ℕ)(p q:ℝ[X]):
    Polynomial.derivative^[r] (p+q)=Polynomial.derivative^[r] p+Polynomial.derivative^[r] q:=by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Function.iterate_succ_apply',ih,derivative_add]
theorem iter_deriv_linear (r:ℕ)(a:ℝ)(Q:ℝ[X]):
    Polynomial.derivative^[r] ((X+C a)*Q)=
      (X+C a)*(Polynomial.derivative^[r] Q)+(r:ℝ[X])*Polynomial.derivative^[r-1] Q:=by
  rw [add_mul,iter_deriv_add,mul_comm X Q,iterate_derivative_mul_X,iterate_derivative_C_mul,nsmul_eq_mul]
  ring

/-- All elementary symmetric coefficients through k-1 remain nonnegative
when one actual list entry is deleted. Proof via the final real critical
point of the deleted polynomial, avoiding a black-box interlacing theorem. -/
theorem gamma_delete {k:ℕ}{s:Finset K}{l:K→ℝ}{p:K}
    (hk:1≤k)(hc:k≤s.card)(hp:p∈s)(h:gamma k s l):
    gamma (k-1) (s.erase p) l:=by
  let r:=s.card-k
  let P:=ppoly s l
  let Q:=ppoly (s.erase p) l
  let D:=Polynomial.derivative^[r] P
  let E:=Polynomial.derivative^[r] Q
  have Pcoeff:CoeffNN D:=gamma_derivative_coeff hc h
  have rd:r≤s.card:=Nat.sub_le _ _
  obtain ⟨Ds,Dl,Dd⟩:=iterate_split_lc (ppoly_split s l) (ppoly_lc s l) r (by rw [ppoly_degree];exact rd)
  have hcq:(s.erase p).card=s.card-1:=card_erase_of_mem hp
  have rq:r≤(s.erase p).card:=by unfold r;omega
  obtain ⟨Es,El,Ed⟩:=iterate_split_lc (ppoly_split (s.erase p) l) (ppoly_lc (s.erase p) l) r
    (by rw [ppoly_degree];exact rq)
  have Enz:E≠0:=fun e=>El.ne' (by change E.leadingCoeff=0;rw [e];simp)
  have peq:P=(X+C (l p))*Q:=ppoly_erase s l hp
  have same:D=(X+C (l p))*E+(r:ℝ[X])*Polynomial.derivative^[r-1] Q:=by
    unfold D P E at *
    change Polynomial.derivative^[r] (ppoly s l)=_
    rw [show ppoly s l=(X+C (l p))*Q from peq]
    exact iter_deriv_linear _ _ _
  have rootsNonpos:∀z∈E.roots,z≤0:=by
    by_contra! hn
    obtain ⟨u,hu,hup⟩:=hn
    have ne:E.roots.toFinset.Nonempty:=⟨u,Multiset.mem_toFinset.mpr hu⟩
    let z:=E.roots.toFinset.max' ne
    have hz:z∈E.roots:=Multiset.mem_toFinset.mp (max'_mem _ ne)
    have hmax:∀x∈E.roots,x≤z:=fun x hx=>le_max' _ _ (Multiset.mem_toFinset.mpr hx)
    have zp:0<z:=hup.trans_le (hmax _ hu)
    have he:E.eval z=0:=(Polynomial.mem_roots Enz).mp hz
    have dpos:0<D.eval z:=coeffNN_eval_pos Pcoeff Dl zp
    by_cases hr0:r=0
    · have p0:D.eval z=0:=by
        rw [same,eval_add,eval_mul,he,eval_mul]
        simp [hr0]
      linarith
    · let F:=Polynomial.derivative^[r-1] Q
      have eF:F.derivative=E:=by
        have e:=(Function.iterate_succ_apply' (Polynomial.derivative : ℝ[X]→ℝ[X]) (r-1) Q).symm
        rw [show (r-1).succ=r by omega] at e
        exact e
      have fdeg:0<F.natDegree:=by
        obtain ⟨_,_,d⟩:=iterate_split_lc (ppoly_split (s.erase p) l) (ppoly_lc (s.erase p) l)
          (r-1) (by rw [ppoly_degree];omega)
        change F.natDegree=(ppoly (s.erase p) l).natDegree-(r-1) at d
        rw [d,ppoly_degree]
        omega
      obtain ⟨Fs,Fl,_⟩:=iterate_split_lc (ppoly_split (s.erase p) l) (ppoly_lc (s.erase p) l)
        (r-1) (by rw [ppoly_degree];omega)
      have val:F.eval z≤0:=last_critical_nonpos Fs Fl fdeg (by rw [eF];exact he)
        (by rw [eF];exact hmax)
      have pval:D.eval z=(r:ℝ)*F.eval z:=by
        rw [same,eval_add,eval_mul,he,mul_zero,zero_add,eval_mul]
        simp [F]
      rw [pval] at dpos
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) val)) dpos
  have ENN:CoeffNN E:=split_coeffNN Es El.le rootsNonpos
  apply derivative_coeff_recover (by omega : k-1≤(s.erase p).card)
  have eq:(s.erase p).card-(k-1)=r:=by unfold r;omega
  rw [eq]
  exact ENN

theorem backward_multiplicity {P:ℝ[X]}(hs:P.Splits)(hl:0<P.leadingCoeff)(r:ℕ)
    (hr:r≤P.natDegree)(z:ℝ)(h:2≤(Polynomial.derivative^[r] P).rootMultiplicity z):
    r+2≤P.rootMultiplicity z:=by
  induction r generalizing P with
  | zero => simpa using h
  | succ r ih =>
    have dp:0<P.natDegree:=by omega
    have h2:2≤(Polynomial.derivative^[r] P.derivative).rootMultiplicity z:=by
      simpa only [Function.iterate_succ_apply] using h
    have e:=ih (split_derivative hs dp) (derivative_lc_positive hl dp)
      (by rw [Polynomial.natDegree_derivative];omega) h2
    have he:=repeated_critical_multiplicity hs dp z (by omega :2≤P.derivative.rootMultiplicity z)
    omega

theorem ppoly_zero_count (s:Finset K)(l:K→ℝ):
    (ppoly s l).rootMultiplicity 0=(s.filter fun i=>l i=0).card:=by
  classical
  rw [←Polynomial.count_roots]
  unfold ppoly
  rw [Polynomial.roots_prod _ _ (monic_prod_of_monic _ _ (fun i _=>monic_X_add_C _)).ne_zero,
    Multiset.count_bind]
  simp_rw [Polynomial.roots_X_add_C,Multiset.count_singleton]
  change (∑i∈s,if (0:ℝ)=-l i then 1 else 0)=_
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  apply sum_congr rfl;intro i _
  by_cases hi:l i=0 <;> simp [hi,neg_eq_zero,eq_comm]
theorem epoly_filter_nezero (s:Finset K)(l:K→ℝ):
    epoly (s.filter fun i=>l i≠0) l=epoly s l:=by
  classical
  unfold epoly
  have eq:=Finset.prod_filter_mul_prod_filter_not s (fun i=>l i≠0) (fun i=>(1+C (l i)*X:ℝ[X]))
  have h:(∏i∈s.filter (fun i=>¬l i≠0),(1+C (l i)*X:ℝ[X]))=1:=by
    apply prod_eq_one;intro i hi
    have e:l i=0:=not_ne_iff.mp (mem_filter.mp hi).2
    simp [e]
  rwa [h,mul_one] at eq
theorem gamma_filter_nezero {k:ℕ}{s:Finset K}{l:K→ℝ}(h:gamma k s l):
    gamma k (s.filter fun i=>l i≠0) l:=by
  intro j hj
  rw [←epoly_coeff,epoly_filter_nezero,epoly_coeff]
  exact h _ hj

/-- Strict positivity of e_(k-1) for a genuinely signed Gamma_k list. -/
theorem gamma_strict_prev {k:ℕ}{s:Finset K}{l:K→ℝ}
    (hk:2≤k)(hc:k≤s.card)(h:gamma k s l)(hneg:∃i∈s,l i<0):
    0<elementary s l (k-1):=by
  by_contra! non
  have ez:elementary s l (k-1)=0:=le_antisymm non (h _ (by omega))
  let r:=s.card-k
  let P:=ppoly s l
  let D:=Polynomial.derivative^[r] P
  have dNN:CoeffNN D:=gamma_derivative_coeff hc h
  obtain ⟨Ds,Dl,Ddeg⟩:=iterate_split_lc (ppoly_split s l) (ppoly_lc s l) r (by rw [ppoly_degree];exact Nat.sub_le _ _)
  have dd:D.natDegree=k:=by
    change D.natDegree=(ppoly s l).natDegree-r at Ddeg
    rw [Ddeg,ppoly_degree]
    unfold r
    omega
  have dnz:D≠0:=fun e=>Dl.ne' (by change D.leadingCoeff=0;rw [e];simp)
  have nonpos:∀z∈D.roots,z≤0:=by
    intro z hz
    by_contra! hzp
    exact (coeffNN_eval_pos dNN Dl hzp).ne' ((Polynomial.mem_roots dnz).mp hz)
  have c1:D.coeff 1=0:=by
    unfold D P
    rw [coeff_iterate_derivative,show 1+r=s.card-(k-1) by unfold r;omega,
      ppoly_coeff s l (by omega :k-1≤s.card),ez,nsmul_zero]
  have d1:D.derivative.IsRoot 0:=by
    change D.derivative.eval 0=0
    rw [←coeff_zero_eq_eval_zero,coeff_derivative,c1]
    simp
  have d0:D.IsRoot 0:=by
    by_contra hn
    have neg:∀z∈D.roots,z<0:=by
      intro z hz
      apply lt_of_le_of_ne (nonpos z hz)
      intro e
      subst z
      exact hn ((Polynomial.mem_roots dnz).mp hz)
    exact (derivative_positive_above_roots Ds Dl (by rw [dd];omega) neg).ne' d1
  have rm:2≤D.rootMultiplicity 0:=
    (Polynomial.one_lt_rootMultiplicity_iff_isRoot dnz).mpr ⟨d0,d1⟩
  have back:=backward_multiplicity (ppoly_split s l) (ppoly_lc s l) r
    (by rw [ppoly_degree];exact Nat.sub_le _ _) 0 rm
  change r+2≤(ppoly s l).rootMultiplicity 0 at back
  rw [ppoly_zero_count] at back
  let t:=s.filter fun i=>l i≠0
  have part:(s.filter fun i=>l i=0).card+t.card=s.card:=by
    simpa [t] using card_filter_add_card_filter_not (s:=s) (fun i=>l i=0)
  have tc:t.card≤k-2:=by unfold r at back;omega
  have ht:gamma t.card t l:=fun j hj=>gamma_filter_nezero h j (hj.trans (by omega))
  have C:CoeffNN (ppoly t l):=by
    have e:=gamma_derivative_coeff (le_refl t.card) ht
    simpa only [Nat.sub_self,Function.iterate_zero_apply] using e
  obtain ⟨i,hi,hn⟩:=hneg
  have hit:i∈t:=mem_filter.mpr ⟨hi,hn.ne⟩
  have e:(ppoly t l).eval (-l i)=0:=by
    rw [ppoly_erase t l hit,eval_mul,eval_add,eval_X,eval_C]
    ring
  exact (coeffNN_eval_pos C (ppoly_lc t l) (neg_pos.mpr hn)).ne' e

/-- Effective rank of a signed elementary-symmetric spectrum under the
exact no-clipping condition. -/
theorem gamma_effective_rank {k:ℕ}{s:Finset K}{l:K→ℝ}
    (hk:2≤k)(hc:k≤s.card)(h:gamma k s l)(hneg:∃i∈s,l i<0)
    (T S:ℝ)(hT:T=∑i∈s,l i)(hS:S=∑i∈s,l i^2)
    (ht:0<T)(hs:0<S)(hmax:∀i∈s,l i*T≤S):
    (k:ℝ)-1≤T^2/S:=by
  let x(i:K):ℝ:=(T/S)*l i
  have gx:gamma k s x:=gamma_scale h _ (div_nonneg ht.le hs.le)
  have xn:∃i∈s,x i<0:=by
    obtain ⟨i,hi,hn⟩:=hneg
    exact ⟨i,hi,mul_neg_of_pos_of_neg (div_pos ht hs) hn⟩
  have xmax(i:K)(hi:i∈s):x i≤1:=by
    unfold x
    rw [mul_comm (T/S),←mul_div_assoc,div_le_iff₀ hs,one_mul]
    exact hmax i hi
  have xsum:(∑i∈s,x i)=T^2/S:=by
    unfold x
    rw [←Finset.mul_sum,←hT]
    ring
  have xsq:(∑i∈s,x i^2)=T^2/S:=by
    unfold x
    simp_rw [mul_pow,←Finset.mul_sum,←hS]
    field_simp [hs.ne'] <;> ring
  by_cases hk2:k=2
  · have eq:=elementary_two s x
    rw [xsum,xsq] at eq
    have e:0≤elementary s x 2:=gx _ (by omega)
    have p:0<T^2/S:=div_pos (sq_pos_of_pos ht) hs
    have q:1≤T^2/S:=by
      by_contra! no
      have z:=mul_pos p (sub_pos.mpr no)
      nlinarith only [eq,e,z]
    rw [show (k:ℝ)-1=1 by rw [hk2];norm_num]
    exact q
  have k3:3≤k:=by omega
  let n:=k-3
  have nr:n+3=k:=by unfold n;omega
  have e:=balanced_coefficients s x n (xsum.trans xsq.symm)
  have dp:0<elementary s x (n+2):=by
    rw [show n+2=k-1 by omega]
    exact gamma_strict_prev hk hc gx xn
  have nn:0≤elementary s x (n+3):=gx _ (by omega)
  have sl:0≤∑i∈s,(x i)^2*(1-x i)*elementary (s.erase i) x n:=by
    apply sum_nonneg;intro i hi
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (xmax _ hi)))
      (gamma_delete (by omega :1≤k) hc hi gx n (by omega))
  have e2:0≤((T^2/S)-((n+2:ℕ):ℝ))*elementary s x (n+2):=by
    rw [xsum] at e
    nlinarith only [e,sl,mul_nonneg (by positivity:0≤((n+3:ℕ):ℝ)) nn]
  have conclusion:((n+2:ℕ):ℝ)≤T^2/S:=sub_nonneg.mp (nonneg_of_mul_nonneg_left e2 dp)
  have n2:n+2=k-1:=by omega
  rw [n2,Nat.cast_sub (by omega:1≤k)] at conclusion
  simpa using conclusion
#print axioms gamma_delete
#print axioms gamma_strict_prev
#print axioms gamma_effective_rank
end
end SchmidtTwo
