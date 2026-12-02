module

public import OboudiTrace
public import Mathlib.Algebra.Polynomial.Reverse

@[expose] public section

namespace OboudiTrace
open Polynomial OboudiAux
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def normNeg (p:ℤ[X]) : ℤ[X] := (-1)^p.natDegree * p.comp (-X)

theorem normNeg_degree (p:ℤ[X]) : (normNeg p).natDegree = p.natDegree := by
  unfold normNeg
  rw [show ((-1:ℤ[X])^p.natDegree) = C ((-1:ℤ)^p.natDegree) by simp,
    natDegree_C_mul (by positivity : (-1:ℤ)^p.natDegree ≠ 0),
    natDegree_comp]
  simp

theorem normNeg_monic (p:ℤ[X]) (hm:p.Monic) : (normNeg p).Monic :=
  hm.neg_one_pow_natDegree_mul_comp_neg_X

theorem normNeg_roots (p:ℤ[X]) : rootsR (normNeg p) = (rootsR p).map Neg.neg := by
  unfold normNeg rootsR overR
  simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_neg,Polynomial.map_one,Polynomial.map_comp,Polynomial.map_X]
  rw [show ((-1:ℝ[X])^p.natDegree) = C ((-1:ℝ)^p.natDegree) by simp,
    roots_C_mul _ (by positivity), roots_comp_neg_X]

theorem normNeg_splits (p:ℤ[X]) (hm:p.Monic) (hs:(overR p).Splits) : (overR (normNeg p)).Splits := by
  rw [splits_iff_card_roots]
  change (rootsR (normNeg p)).card = _
  rw [normNeg_roots,Multiset.card_map,←hs.natDegree_eq_card_roots,
    hm.natDegree_map, (normNeg_monic p hm).natDegree_map,normNeg_degree]

theorem evalR_pos (p:ℤ[X]) (hm:p.Monic) (h:∀ i,0≤p.coeff i) {x:ℝ} (hx:0<x) : 0<(overR p).eval x := by
  rw [eval_eq_sum_range]
  apply Finset.sum_pos'
  · intro i hi
    exact mul_nonneg (by simpa using (show (0:ℝ)≤(p.coeff i:ℝ) by exact_mod_cast h i)) (pow_nonneg hx.le _)
  · refine ⟨(overR p).natDegree,Finset.mem_range.mpr (Nat.lt_succ_self _),?_⟩
    rw [←leadingCoeff, (hm.map _).leadingCoeff,one_mul]
    positivity

theorem norm_product (p:ℤ[X]) (hm:p.Monic) (hs:(overR p).Splits) :
    (rootsR (normNeg p)).prod = (p.coeff 0:ℝ) := by
  rw [normNeg_roots]
  have h := hs.coeff_zero_eq_prod_roots_of_monic (hm.map (Int.castRingHom ℝ))
  rw [Multiset.prod_map_neg,←hs.natDegree_eq_card_roots]
  simpa [coeff_map] using h.symm

theorem log_count {n γ m:ℕ} (hm:0<m) (hc:2^(3*γ)≤m*2^n) :
    ((3:ℝ)*γ-n)/2 ≤ c*Real.log m := by
  have h: (2:ℝ)^(3*γ)≤(m:ℝ)*2^n := by exact_mod_cast hc
  have hp : (0:ℝ)<m := by exact_mod_cast hm
  have hl := Real.log_le_log (by positivity : (0:ℝ)<2^(3*γ)) h
  rw [Real.log_pow,Real.log_mul hp.ne' (by positivity),Real.log_pow] at hl
  have h2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  unfold c
  rw [one_div,mul_comm ((2*Real.log 2)⁻¹),←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  push_cast at hl
  linarith

theorem normNeg_mul (p q:ℤ[X]) (hp:p.Monic) (hq:q.Monic) :
    normNeg (p*q)=normNeg p*normNeg q := by
  unfold normNeg
  rw [natDegree_mul hp.ne_zero hq.ne_zero,pow_add,mul_comp]
  ring

theorem normNeg_pow (p:ℤ[X]) (hp:p.Monic) (n:ℕ) :
    normNeg (p^n)=(normNeg p)^n := by
  induction n with
  | zero => simp [normNeg]
  | succ n ih => rw [pow_succ,normNeg_mul _ _ (hp.pow n) hp,ih,pow_succ]

theorem normNeg_involutive (p:ℤ[X]) : normNeg (normNeg p)=p := by
  change (-1)^(normNeg p).natDegree * (normNeg p).comp (-X)=p
  rw [normNeg_degree]
  unfold normNeg
  rw [mul_comp,pow_comp,neg_comp,one_comp,comp_assoc,neg_comp,X_comp,neg_neg,comp_X]
  rw [←mul_assoc,←mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]

theorem classify_poly (P:ℤ[X]) (n γ m:ℕ)
    (hmono:P.Monic) (hdeg:P.natDegree=n) (hn:1≤n) (hγ:γ≤n)
    (hs:(overR P).Splits) (hcoeff:∀i,0≤P.coeff i)
    (hlow:∀i<γ,P.coeff i=0) (hconst:P.coeff γ=(m:ℤ)) (hm:0<m)
    (hpred:P.coeff (n-1)=(n:ℤ))
    (hpar:P.eval (-1)≠0) (hcnt:2^(3*γ)≤m*2^n) :
    ∃ u v:ℕ, γ=u+v ∧ n=2*u+3*v ∧ m=2^u ∧
      P=X^γ*(X+2)^u*(X^2+3*X+1)^v := by
  obtain ⟨p,hP⟩ := X_pow_dvd_iff.mpr hlow
  have hpm : p.Monic := (monic_X_pow γ).of_mul_monic_left (hP ▸ hmono)
  have hpd : p.natDegree=n-γ := by
    have h := hdeg
    rw [hP,natDegree_mul (pow_ne_zero _ X_ne_zero) hpm.ne_zero,natDegree_X_pow] at h
    omega
  have hpc : p.coeff 0=(m:ℤ) := by
    have h := hconst
    rw [hP,coeff_X_pow_mul'] at h
    simpa using h
  have hps : (overR p).Splits := by
    apply hs.of_dvd (hmono.map _).ne_zero
    refine ⟨overR (X^γ),?_⟩
    rw [hP]
    simp [Polynomial.map_mul,mul_comm]
  have hg : γ<n := by
    by_contra! hh
    have h := hlow (n-1) (by omega)
    rw [hpred] at h
    exact (by exact_mod_cast (Nat.ne_of_gt hn) : (n:ℤ)≠0) h
  have hpnext : (overR p).nextCoeff=(n:ℝ) := by
    rw [nextCoeff,hpm.natDegree_map,hpd,if_neg (by omega : n-γ≠0)]
    rw [coeff_map]
    have h := hpred
    rw [hP,coeff_X_pow_mul'] at h
    have he : n-1-γ=n-γ-1 := by omega
    rw [he,if_pos (by omega : γ≤n-1)] at h
    rw [h]
    simp
  have hsum : (rootsR (normNeg p)).sum=(n:ℝ) := by
    rw [normNeg_roots,Multiset.sum_map_neg']
    rw [hps.nextCoeff_eq_neg_sum_roots_of_monic (hpm.map _) ] at hpnext
    exact hpnext
  have hcard : (rootsR (normNeg p)).card=n-γ := by
    rw [normNeg_roots,Multiset.card_map,←hps.natDegree_eq_card_roots,hpm.natDegree_map,hpd]
  have hprod : (rootsR (normNeg p)).prod=(m:ℝ) := by rw [norm_product p hpm hps,hpc]; simp
  have hpos : ∀ x∈rootsR (normNeg p),0<x := by
    intro x hx
    rw [normNeg_roots,Multiset.mem_map] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    have hroot := isRoot_of_mem_roots hy
    change (overR p).eval y=0 at hroot
    have hy0 : y≠0 := by
      rintro rfl
      rw [←coeff_zero_eq_eval_zero,coeff_map,hpc] at hroot
      exact (by exact_mod_cast (Nat.ne_of_gt hm) : (m:ℝ)≠0) hroot
    have hyP : (overR P).eval y=0 := by rw [hP]; simp [Polynomial.map_mul,hroot]
    by_contra! h
    have hypos : 0<y := lt_of_le_of_ne (by linarith) (Ne.symm hy0)
    exact (evalR_pos P hmono hcoeff hypos).ne' hyP
  have hnot1 : ∀ x∈rootsR (normNeg p),x≠1 := by
    intro x hx he
    rw [normNeg_roots,Multiset.mem_map] at hx
    obtain ⟨y,hy,hyx⟩ := hx
    have hy : y= -1 := by change -y=x at hyx; linarith
    have hroot := isRoot_of_mem_roots (hy ▸ ‹y∈rootsR p›)
    change (overR p).eval (-1)=0 at hroot
    have h0 : (overR P).eval (-1)=0 := by rw [hP]; simp [Polynomial.map_mul,hroot]
    apply hpar
    have hh : ((P.eval (-1):ℤ):ℝ)=0 := by
      rw [eval_map] at h0
      have hE := eval₂_hom (f:=Int.castRingHom ℝ) (p:=P) (-1)
      have hneg : (Int.castRingHom ℝ) (-1) = -1 := by simp
      rw [hneg,h0] at hE
      exact hE.symm
    exact_mod_cast hh
  have htr := trace_bound (normNeg p) (normNeg_monic p hpm) (normNeg_splits p hpm hps) hpos hnot1
  have he : delta (normNeg p)=0 := by
    have h := htr.1
    unfold delta at h ⊢
    rw [hsum,hcard,hprod] at h ⊢
    push_cast [Nat.cast_sub hγ] at h ⊢
    linarith [log_count hm hcnt]
  obtain ⟨u,v,huv⟩ := htr.2 he
  have hroots : rootsR (normNeg p)=u • ({2}:Multiset ℝ)+v • ({a,z}:Multiset ℝ) := by
    rw [huv]
    change ((L ^ u * Q ^ v).map (Int.castRingHom ℝ)).roots = _
    rw [Polynomial.map_mul,roots_mul, Polynomial.map_pow,Polynomial.map_pow,roots_pow,roots_pow]
    change u • rootsR L + v • rootsR Q = _
    rw [L_roots,Q_roots]
    exact mul_ne_zero ((L_monic.pow u).map _).ne_zero ((Q_monic.pow v).map _).ne_zero
  have hcard2 : n-γ=u+2*v := by
    rw [hroots,Multiset.card_add,Multiset.card_nsmul,Multiset.card_nsmul] at hcard
    simpa [mul_comm] using hcard.symm
  have hsum2 : (n:ℝ)=2*u+3*v := by
    rw [hroots,Multiset.sum_add,Multiset.sum_nsmul,Multiset.sum_nsmul] at hsum
    have haz : a+z=3 := by unfold a z; ring
    simpa [haz,mul_comm] using hsum.symm
  have hn2 : n=2*u+3*v := by exact_mod_cast hsum2
  have hg2 : γ=u+v := by omega
  have hprod2 : (m:ℝ)=2^u := by
    rw [hroots,Multiset.prod_add,Multiset.prod_nsmul,Multiset.prod_nsmul] at hprod
    have haz : a*z=1 := by
      unfold a z
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
    simpa [haz] using hprod.symm
  have hm2 : m=2^u := by exact_mod_cast hprod2
  refine ⟨u,v,hg2,hn2,hm2,?_⟩
  have hNL : normNeg L = X+2 := by unfold normNeg; rw [show L.natDegree=1 from natDegree_X_sub_C 2]; simp [L] <;> ring
  have hNQ : normNeg Q = X^2+3*X+1 := by unfold normNeg; rw [Q_degree]; simp [Q] <;> ring
  have hPN := congrArg normNeg huv
  rw [normNeg_involutive,normNeg_mul _ _ (L_monic.pow u) (Q_monic.pow v),
    normNeg_pow _ L_monic,normNeg_pow _ Q_monic,hNL,hNQ] at hPN
  rw [hP,hPN,mul_assoc]

#print axioms classify_poly
end
end OboudiTrace
