module

public import OboudiAux
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.Tactic.ComputeDegree
public import Lean.Elab.Tactic.Omega

@[expose] public section


namespace OboudiTrace
open Polynomial OboudiAux
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def Q : ℤ[X] := X^2 - C 3 * X + 1
def L : ℤ[X] := X - C 2
abbrev overR (p : ℤ[X]) : ℝ[X] := p.map (Int.castRingHom ℝ)
abbrev rootsR (p : ℤ[X]) : Multiset ℝ := (overR p).roots

theorem Q_degree : Q.natDegree = 2 := by
  unfold Q
  compute_degree <;> norm_num
theorem Q_monic : Q.Monic := by
  unfold Monic
  rw [leadingCoeff, Q_degree]
  norm_num [Q, coeff_X_pow, coeff_C_mul, coeff_X]
  change (1:ℤ[X]).coeff 2 = 0
  simp [coeff_one]
theorem L_monic : L.Monic := monic_X_sub_C _
theorem Q_eval (x:ℝ) : (overR Q).eval x = q x := by
  simp [Q,q]
theorem Q_factor : overR Q = (X-C a)*(X-C z) := by
  have ha := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have hsum : a+z=3 := by unfold a z; ring
  have hprod : a*z=1 := by unfold a z; nlinarith
  simp only [Q, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one,
    Int.coe_castRingHom]
  have hsum' : C a+C z=(C 3:ℝ[X]) := by rw [← map_add C,hsum]
  have hprod' : C a*C z=(1:ℝ[X]) := by rw [← map_mul C,hprod,C_1]
  calc
    X^2-C (3:ℝ)*X+1 = X^2-(C a+C z)*X+C a*C z := by rw [hsum',hprod']
    _ = _ := by ring
theorem Q_roots : rootsR Q = {a,z} := by
  change (overR Q).roots = _
  rw [Q_factor, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C,roots_X_sub_C]
  rfl
theorem Q_splits : (overR Q).Splits := by
  rw [Q_factor]
  exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)
theorem L_map : overR L = X-C (2:ℝ) := by simp [L, map_ofNat]
theorem L_roots : rootsR L = {2} := by
  change (overR L).roots = _
  rw [L_map,roots_X_sub_C]
theorem L_splits : (overR L).Splits := by
  rw [L_map]
  exact Splits.X_sub_C _

private theorem Q_no_rat_root (r:ℚ) : aeval r Q ≠ 0 := by
  intro hr
  obtain ⟨k,hk,hdiv⟩ := exists_integer_of_is_root_of_monic
    (A:=ℤ) (K:=ℚ) Q_monic hr
  have hdiv' : k∣(1:ℤ) := by simpa [Q,coeff_X_pow,coeff_C_mul,coeff_X] using hdiv
  have hk' : r=(k:ℚ) := hk
  rw [hk'] at hr
  have hr' : (k:ℚ)^2-3*k+1=0 := by
    simpa [Q, aeval_def] using hr
  have hk_int : k^2-3*k+1=0 := by exact_mod_cast hr'
  have hkunit : IsUnit k := isUnit_of_dvd_one hdiv'
  have hcases : k=1 ∨ k= -1 := Int.isUnit_iff.mp hkunit
  rcases hcases with rfl|rfl <;> norm_num at hk_int

private theorem q_no_nontrivial_linear {x:ℝ} (hx:q x=0) (A B:ℤ)
    (h:(A:ℝ)*x+B=0) : A=0 ∧ B=0 := by
  by_cases hA:A=0
  · subst A; norm_num at h; exact ⟨rfl,h⟩
  · have hAR : (A:ℝ)≠0 := by exact_mod_cast hA
    let r : ℚ := -(B:ℚ)/(A:ℚ)
    have hxr : x=(r:ℝ) := by
      simp [r]
      apply (eq_div_iff hAR).2
      linarith
    have hrr : aeval r Q=0 := by
      apply Rat.cast_injective (α:=ℝ)
      change ((aeval r Q : ℚ):ℝ) = ((0:ℚ):ℝ)
      simp [Q, aeval_def, ← hxr, q] at *
      exact hx
    exact (Q_no_rat_root r hrr).elim

private theorem remainder_linear (p:ℤ[X]) :
    ∃ A B : ℤ, p %ₘ Q = C A*X+C B := by
  have hne : Q≠1 := by
    intro h
    have hd := Q_degree
    rw [h] at hd
    norm_num at hd
  have hd := natDegree_modByMonic_lt p Q_monic hne
  rw [Q_degree] at hd
  exact exists_eq_X_add_C_of_natDegree_le_one (by omega)

private theorem eval_remainder (p:ℤ[X]) (x:ℝ) (hx:q x=0) :
    (overR p).eval x = (overR (p %ₘ Q)).eval x := by
  have h := congrArg (fun s:ℤ[X] => (overR s).eval x) (modByMonic_add_div p Q)
  simp [Polynomial.map_add,Polynomial.map_mul,Q_eval,hx] at h
  exact h.symm

theorem Q_dvd_of_real_root {p:ℤ[X]} {x:ℝ} (hx:q x=0)
    (hr:(overR p).IsRoot x) : Q ∣ p := by
  obtain ⟨A,B,hAB⟩ := remainder_linear p
  have h := eval_remainder p x hx
  rw [hAB] at h
  have hh : (A:ℝ)*x+B=0 := by
    change (overR p).eval x=0 at hr
    rw [hr] at h
    simpa [Polynomial.map_add, Polynomial.map_mul] using h.symm
  obtain ⟨hA,hB⟩ := q_no_nontrivial_linear hx A B hh
  apply (modByMonic_eq_zero_iff_dvd Q_monic).mp
  rw [hAB,hA,hB]; simp

theorem q_product_integral (p:ℤ[X]) (hm:p.Monic) (hs:(overR p).Splits) :
    ∃ k:ℤ, ((rootsR p).map q).prod=(k:ℝ) := by
  obtain ⟨A,B,hAB⟩ := remainder_linear p
  have ha : q a=0 := by rw [q_factor]; ring
  have hz : q z=0 := by rw [q_factor]; ring
  have hA := eval_remainder p a ha
  have hZ := eval_remainder p z hz
  rw [hAB] at hA hZ
  have hA' : (overR p).eval a=(A:ℝ)*a+B := by
    simpa [Polynomial.map_add,Polynomial.map_mul] using hA
  have hZ' : (overR p).eval z=(A:ℝ)*z+B := by
    simpa [Polynomial.map_add,Polynomial.map_mul] using hZ
  have hsum : a+z=3 := by unfold a z; ring
  have hprod : a*z=1 := by unfold a z; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
  refine ⟨A^2+3*A*B+B^2,?_⟩
  have hqfun : q=(fun x=>(a-x)*(z-x)) := by
    funext x; rw [q_factor]; ring
  rw [hqfun,Multiset.prod_map_mul]
  change ((overR p).roots.map (a-·)).prod * ((overR p).roots.map (z-·)).prod = _
  rw [←hs.eval_eq_prod_roots_of_monic (hm.map _) a,←hs.eval_eq_prod_roots_of_monic (hm.map _) z,hA',hZ']
  push_cast
  calc
    _ = (A:ℝ)^2*(a*z)+A*B*(a+z)+B^2 := by ring
    _ = _ := by rw [hsum,hprod]; ring

private theorem log_integer_nonneg (k:ℤ) (hk:k≠0) : 0≤Real.log (k:ℝ) := by
  rw [←Real.log_abs]
  apply Real.log_nonneg
  have hpos : 0 < |k| := abs_pos.mpr hk
  exact_mod_cast (show (1:ℤ)≤|k| by omega)

private theorem mapped_log (s:Multiset ℝ) (f:ℝ→ℝ) (h:∀x∈s,f x≠0) :
    ((s.map fun x=>Real.log (f x)).sum)=Real.log (s.map f).prod := by
  rw [Real.log_multiset_prod]
  · rw [Multiset.map_map]; rfl
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hy
    exact h x hx

private theorem eval_cast (p:ℤ[X]) (k:ℤ) :
    (overR p).eval (k:ℝ)=(p.eval k:ℤ) := by
  rw [eval_map]
  exact eval₂_hom (f:=Int.castRingHom ℝ) (p:=p) k

private theorem log_roots_one_nonneg (p:ℤ[X]) (hm:p.Monic) (hs:(overR p).Splits)
    (h:∀x∈rootsR p,x≠1) :
    0≤Real.log ((rootsR p).map fun x=>x-1).prod := by
  have he := hs.eval_eq_prod_roots_of_monic (hm.map (Int.castRingHom ℝ)) 1
  have hlog : (fun x:ℝ=>Real.log (x-1))=(fun x:ℝ=>Real.log (1-x)) := by
    funext x
    rw [show x-1= -(1-x) by ring,Real.log_neg_eq_log]
  rw [←mapped_log _ _ (fun x hx=>sub_ne_zero.mpr (h x hx)),hlog,
    mapped_log _ _ (fun x hx=>sub_ne_zero.mpr (Ne.symm (h x hx)))]
  change 0≤Real.log ((overR p).roots.map (1-·)).prod
  rw [←he,show (1:ℝ)=((1:ℤ):ℝ) by norm_num,eval_cast]
  apply log_integer_nonneg
  intro h0
  have hroot : (overR p).IsRoot 1 := by
    change (overR p).eval 1=0
    rw [show (1:ℝ)=((1:ℤ):ℝ) by norm_num,eval_cast,h0]
    simp
  exact h 1 ((mem_roots (hm.map _).ne_zero).2 hroot) rfl

private theorem sum_F (s:Multiset ℝ) :
    (s.map F).sum =
      s.sum-(3/2:ℝ)*s.card-c*(s.map Real.log).sum-
      b*(s.map fun x=>Real.log (x-1)).sum-
      (1/10:ℝ)*(s.map fun x=>Real.log (q x)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one,ih,F]
    ring

private theorem positive_sum (s:Multiset ℝ) (hne:s≠0) (h:∀x∈s,0<F x) :
    0<(s.map F).sum := by
  induction s using Multiset.induction_on with
  | empty => exact (hne rfl).elim
  | cons x s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons]
    have hx := h x (Multiset.mem_cons_self _ _)
    by_cases hs:s=0
    · simp [hs]; exact hx
    · have h' := ih hs (fun y hy=>h y (Multiset.mem_cons.mpr (Or.inr hy)))
      linarith

def delta (p:ℤ[X]) : ℝ :=
 (rootsR p).sum - (3/2)*(rootsR p).card - c * Real.log (rootsR p).prod

private theorem delta_strict (p:ℤ[X]) (hm:p.Monic) (hs:(overR p).Splits)
    (hne:rootsR p≠0)
    (hp:∀x∈rootsR p,0<x) (h1:∀x∈rootsR p,x≠1)
    (h2:∀x∈rootsR p,x≠2) (hq:∀x∈rootsR p,q x≠0) : 0<delta p := by
  have hF := positive_sum (rootsR p) hne (fun x hx=>auxiliary_positive x (hp x hx) (h1 x hx) (hq x hx) (h2 x hx))
  rw [sum_F] at hF
  have hl := Real.log_multiset_prod (s:=rootsR p) (fun x hx=>(hp x hx).ne')
  rw [←hl,mapped_log _ _ (fun x hx=>sub_ne_zero.mpr (h1 x hx)),mapped_log _ _ hq] at hF
  have h1log := log_roots_one_nonneg p hm hs h1
  obtain ⟨k,hk⟩ := q_product_integral p hm hs
  have hk0 : k≠0 := by
    intro he
    rw [he,Int.cast_zero] at hk
    have hne0 : (0:ℝ)∉(rootsR p).map q := by
      intro hx
      obtain ⟨y,hy,heq⟩:=Multiset.mem_map.mp hx
      exact hq y hy heq
    exact (Multiset.prod_ne_zero hne0) hk
  have hqlog : 0≤Real.log ((rootsR p).map q).prod := by rw [hk]; exact log_integer_nonneg k hk0
  unfold delta
  linarith [mul_nonneg b_pos.le h1log, mul_nonneg (by norm_num : (0:ℝ)≤1/10) hqlog]

private theorem roots_mul_Z {p r:ℤ[X]} (hp:p.Monic) (hr:r.Monic) :
    rootsR (p*r)=rootsR p+rootsR r := by
  change ((p*r).map (Int.castRingHom ℝ)).roots=_
  rw [Polynomial.map_mul, roots_mul (mul_ne_zero (hp.map _).ne_zero (hr.map _).ne_zero)]
private theorem delta_mul {p r:ℤ[X]} (hp:p.Monic) (hr:r.Monic)
    (hpp:∀x∈rootsR p,0<x) (hrp:∀x∈rootsR r,0<x) :
    delta (p*r)=delta p+delta r := by
  unfold delta
  rw [roots_mul_Z hp hr,Multiset.sum_add,Multiset.card_add,Multiset.prod_add,
    Real.log_mul (Multiset.prod_pos hpp).ne' (Multiset.prod_pos hrp).ne']
  push_cast; ring

private theorem delta_L : delta L=0 := by
  unfold delta
  rw [L_roots]
  simp
  unfold c
  have h : Real.log 2≠0 := (Real.log_pos (by norm_num)).ne'
  field_simp <;> ring

private theorem delta_Q : delta Q=0 := by
  unfold delta
  rw [Q_roots]
  have hsum : a+z=3 := by unfold a z; ring
  have hprod : a*z=1 := by unfold a z; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
  simp [hsum,hprod] <;> ring

private theorem splits_factor {p q r:ℤ[X]} (hq:q.Monic) (hp:p.Monic) (hr:r.Monic)
    (he:p=q*r) (hs:(overR p).Splits) : (overR r).Splits := by
  apply hs.of_dvd (hp.map _).ne_zero
  exact ⟨overR q,by rw [he]; simp [Polynomial.map_mul,mul_comm]⟩

private theorem L_dvd_of_real_root {p:ℤ[X]} (h:(overR p).IsRoot 2) : L∣p := by
  apply dvd_iff_isRoot.mpr
  change p.eval 2=0
  change (overR p).eval 2=0 at h
  rw [show (2:ℝ)=((2:ℤ):ℝ) by norm_num,eval_cast] at h
  exact_mod_cast h

theorem trace_bound (p:ℤ[X]) (hm:p.Monic) (hs:(overR p).Splits)
    (hp:∀x∈rootsR p,0<x) (h1:∀x∈rootsR p,x≠1) :
    0≤delta p ∧ (delta p=0 → ∃ u v:ℕ,p=L^u*Q^v) := by
  by_cases h0:rootsR p=0
  · have hdeg : p.natDegree=0 := by
      rw [←hm.natDegree_map (Int.castRingHom ℝ),hs.natDegree_eq_card_roots]
      change (rootsR p).card=0
      simp [h0]
    have he : p=1 := by
      rw [eq_C_of_natDegree_eq_zero hdeg]
      have hLC := hm.leadingCoeff
      rw [leadingCoeff,hdeg] at hLC
      simp [hLC]
    refine ⟨?_,fun _=>⟨0,0,by simp [he]⟩⟩
    simp [delta,h0]
  · by_cases h2 : (2:ℝ)∈rootsR p
    · obtain ⟨r,hr⟩ := L_dvd_of_real_root (isRoot_of_mem_roots h2)
      have hrm:r.Monic := L_monic.of_mul_monic_left (hr ▸ hm)
      have hrs := splits_factor L_monic hm hrm hr hs
      have hroots := roots_mul_Z L_monic hrm
      have hrp:∀x∈rootsR r,0<x := by
        intro y hy
        apply hp y
        rw [hr,hroots,Multiset.mem_add]
        exact Or.inr hy
      have hr1:∀x∈rootsR r,x≠1 := by
        intro y hy
        apply h1 y
        rw [hr,hroots,Multiset.mem_add]
        exact Or.inr hy
      have hLpos:∀x∈rootsR L,0<x := by
        intro y hy
        rw [L_roots] at hy; simp at hy; subst y; norm_num
      have hrdeg:r.natDegree<p.natDegree := by
        rw [hr,natDegree_mul L_monic.ne_zero hrm.ne_zero,show L.natDegree=1 from natDegree_X_sub_C 2]
        omega
      have hi := trace_bound r hrm hrs hrp hr1
      have hd:delta p=delta r := by
        rw [hr,delta_mul L_monic hrm hLpos hrp,delta_L,zero_add]
      refine ⟨hd ▸ hi.1,?_⟩
      intro he
      obtain ⟨u,v,huv⟩ := hi.2 (hd.symm.trans he)
      refine ⟨u+1,v,?_⟩
      rw [hr,huv,pow_succ']; ring
    · by_cases hqroot:∃ x∈rootsR p,q x=0
      · obtain ⟨x,hx,hq⟩ := hqroot
        obtain ⟨r,hr⟩ := Q_dvd_of_real_root hq (isRoot_of_mem_roots hx)
        have hrm:r.Monic := Q_monic.of_mul_monic_left (hr ▸ hm)
        have hrs := splits_factor Q_monic hm hrm hr hs
        have hroots := roots_mul_Z Q_monic hrm
        have hrp:∀ x∈rootsR r,0<x := by
          intro y hy
          apply hp y
          rw [hr,hroots,Multiset.mem_add]
          exact Or.inr hy
        have hr1:∀ x∈rootsR r,x≠1 := by
          intro y hy
          apply h1 y
          rw [hr,hroots,Multiset.mem_add]
          exact Or.inr hy
        have hQpos:∀ x∈rootsR Q,0<x := by
          intro y hy
          rw [Q_roots] at hy
          simp at hy
          rcases hy with rfl|rfl <;> linarith [alpha_beta_bounds.1,alpha_beta_bounds.2.2.1]
        have hdeg:r.natDegree<p.natDegree := by
          rw [hr,natDegree_mul Q_monic.ne_zero hrm.ne_zero,Q_degree]
          omega
        have hi := trace_bound r hrm hrs hrp hr1
        have hd:delta p=delta r := by
          rw [hr,delta_mul Q_monic hrm hQpos hrp,delta_Q,zero_add]
        refine ⟨hd ▸ hi.1,?_⟩
        intro he
        obtain ⟨u,v,huv⟩ := hi.2 (hd.symm.trans he)
        refine ⟨u,v+1,?_⟩
        rw [hr,huv,pow_succ']; ring
      · have hpos := delta_strict p hm hs h0 hp h1
            (fun x hx he=>h2 (he ▸ hx)) (fun x hx he=>hqroot ⟨x,hx,he⟩)
        exact ⟨hpos.le,fun he=>(hpos.ne' he).elim⟩
termination_by p.natDegree

#print axioms trace_bound
end
end OboudiTrace
