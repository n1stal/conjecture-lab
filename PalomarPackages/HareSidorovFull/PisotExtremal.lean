module

public import SchurAlgebraFast
public import PisotDefs
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.ComputeDegree

@[expose] public section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

noncomputable section
namespace SchurPisot
open Polynomial

theorem extremal_parameters_exist :
    ∃ a c : ℝ, 34114/100000 ≤ a ∧ a ≤ 34115/100000 ∧
      358434/1000000 ≤ c ∧ c ≤ 358435/1000000 ∧ V a=0 ∧ W c=0 := by
  have hv : Continuous V := by unfold V; fun_prop
  have hw : Continuous W := by unfold W; fun_prop
  have ha : (0:ℝ) ∈ Set.Icc (V (34114/100000)) (V (34115/100000)) := by
    norm_num [V]
  have hc : (0:ℝ) ∈ Set.Icc (W (358434/1000000)) (W (358435/1000000)) := by
    norm_num [W]
  obtain ⟨a,ha',hVa⟩ := (intermediate_value_Icc (by norm_num) hv.continuousOn) ha
  obtain ⟨c,hc',hWc⟩ := (intermediate_value_Icc (by norm_num) hw.continuousOn) hc
  exact ⟨a,c,ha'.1,ha'.2,hc'.1,hc'.2,hVa,hWc⟩

def extremalQuartic : Polynomial ℤ := X^4 - 3*X^3 + X^2 - 2*X - 1

def quarticEval (x : ℂ) : ℂ := x^4-3*x^3+x^2-2*x-1

theorem extremalQuartic_eval (x : ℂ) : aeval x extremalQuartic = quarticEval x := by
  simp only [extremalQuartic,quarticEval,map_sub,map_add,map_mul,map_pow,aeval_X,map_one,map_ofNat]

theorem extremalQuartic_eval_real (x : ℝ) :
    aeval x extremalQuartic = x^4-3*x^3+x^2-2*x-1 := by
  simp only [extremalQuartic,map_sub,map_add,map_mul,map_pow,aeval_X,map_one,map_ofNat]

theorem q_root {a : ℝ} (ha : 0<a) (hV : V a=0) :
    (1/a)^4-3*(1/a)^3+(1/a)^2-2*(1/a)-1=0 := by
  have hn : a ≠ 0 := ne_of_gt ha
  field_simp
  unfold V at hV
  linarith only [hV]

theorem c_root {c : ℝ} (hW : W c=0) : (-c)^4-3*(-c)^3+(-c)^2-2*(-c)-1=0 := by
  unfold W at hW
  linear_combination hW


theorem extremal_min_modulus {c : ℝ} (hc : 0<c) (hW : W c=0) :
    (∃ z:ℂ, aeval z extremalQuartic=0 ∧ ‖z‖=c) ∧
      ∀ z:ℂ, aeval z extremalQuartic=0 → c≤‖z‖ := by
  constructor
  · refine ⟨-(c:ℂ),?_,?_⟩
    · rw [extremalQuartic_eval]
      unfold quarticEval
      exact_mod_cast c_root hW
    · rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
  · intro z hz
    have hz' : z^4-3*z^3+z^2-2*z=(1:ℂ) := by
      rw [extremalQuartic_eval] at hz
      unfold quarticEval at hz
      linear_combination hz
    have hnorm : 1 ≤ ‖z‖^4+3*‖z‖^3+‖z‖^2+2*‖z‖ := by
      calc
        (1:ℝ) = ‖z^4-3*z^3+z^2-2*z‖ := by rw [hz',norm_one]
        _ ≤ ‖z^4-3*z^3+z^2‖+‖2*z‖ := norm_sub_le _ _
        _ ≤ ‖z^4-3*z^3‖+‖z^2‖+‖2*z‖ := add_le_add (norm_add_le (z^4-3*z^3) (z^2)) le_rfl
        _ ≤ ‖z^4‖+‖3*z^3‖+‖z^2‖+‖2*z‖ := by
          exact add_le_add (add_le_add (norm_sub_le (z^4) (3*z^3)) le_rfl) le_rfl
        _ = _ := by simp [norm_pow]
    by_contra! hlt
    have h4 := pow_le_pow_left₀ (norm_nonneg z) (le_of_lt hlt) 4
    have h3 := pow_le_pow_left₀ (norm_nonneg z) (le_of_lt hlt) 3
    have h2 := pow_le_pow_left₀ (norm_nonneg z) (le_of_lt hlt) 2
    unfold W at hW
    linarith only [hnorm,hlt,h4,h3,h2,hW]


private theorem quartic_identity {R : Type*} [CommRing R] (q c t x : R) :
    x^4-3*x^3+x^2-2*x-1 =
      (x-q)*(x+c)*(x^2-(3-q+c)*x+t) +
      (1-t+(c-q)*(3-q+c)+q*c)*x^2 +
      (-2-(c-q)*t-q*c*(3-q+c))*x + q*c*t - 1 := by ring

theorem quartic_factor_eval {q c t : ℝ} (hq : 0<q) (hc : 0<c)
    (hqr : q^4-3*q^3+q^2-2*q-1=0)
    (hcr : (-c)^4-3*(-c)^3+(-c)^2-2*(-c)-1=0)
    (hprod : q*c*t=1) (z : ℂ) :
    quarticEval z = (z-(q:ℂ))*(z+(c:ℂ))*(z^2-(3-(q:ℂ)+(c:ℂ))*z+(t:ℂ)) := by
  let A := 1-t+(c-q)*(3-q+c)+q*c
  let B := -2-(c-q)*t-q*c*(3-q+c)
  have hAq : A*q+B=0 := by
    have hi := quartic_identity q c t q
    change _ = _ + A*q^2+B*q+q*c*t-1 at hi
    rw [hqr,hprod,sub_self,zero_mul,zero_mul,zero_add] at hi
    have hh : q*(A*q+B)=0 := by linarith only [hi,show q*(A*q+B)=A*q^2+B*q by ring]
    exact (mul_eq_zero.mp hh).resolve_left (ne_of_gt hq)
  have hAc : A*(-c)+B=0 := by
    have hi := quartic_identity q c t (-c)
    change _ = _ + A*(-c)^2+B*(-c)+q*c*t-1 at hi
    rw [hcr,hprod,neg_add_cancel,mul_zero,zero_mul,zero_add] at hi
    have hh : (-c)*(A*(-c)+B)=0 := by linarith only [hi,show (-c)*(A*(-c)+B)=A*(-c)^2+B*(-c) by ring]
    exact (mul_eq_zero.mp hh).resolve_left (by linarith)
  have hA : A=0 := by
    have hh : A*(q+c)=0 := by linear_combination hAq-hAc
    exact (mul_eq_zero.mp hh).resolve_right (by linarith)
  have hB : B=0 := by rw [hA,zero_mul,zero_add] at hAq; exact hAq
  have hA' : (1-(t:ℂ)+((c:ℂ)-(q:ℂ))*(3-(q:ℂ)+(c:ℂ))+(q:ℂ)*(c:ℂ))=0 := by
    dsimp [A] at hA
    exact_mod_cast hA
  have hB' : (-2-((c:ℂ)-(q:ℂ))*(t:ℂ)-(q:ℂ)*(c:ℂ)*(3-(q:ℂ)+(c:ℂ)))=0 := by
    dsimp [B] at hB
    exact_mod_cast hB
  have hprod' : (q:ℂ)*(c:ℂ)*(t:ℂ)=1 := by exact_mod_cast hprod
  unfold quarticEval
  rw [quartic_identity (q:ℂ) (c:ℂ) (t:ℂ) z,hA',hB',hprod']
  ring

theorem quadratic_root_norm {s t : ℝ} (hdisc : s^2<4*t) {z:ℂ}
    (hz : z^2-(s:ℂ)*z+(t:ℂ)=0) : ‖z‖^2=t := by
  have hr := congrArg Complex.re hz
  have hi := congrArg Complex.im hz
  simp [pow_two,Complex.mul_re,Complex.mul_im] at hr hi
  have him : z.im ≠ 0 := by
    intro hzero
    rw [hzero] at hr
    nlinarith only [hr,hdisc,sq_nonneg (2*z.re-s)]
  have he : (2*z.re-s)*z.im=0 := by
    linarith only [hi,show (2*z.re-s)*z.im=z.re*z.im+z.im*z.re-s*z.im by ring]
  have hre : 2*z.re=s := by
    have he' := (mul_eq_zero.mp he).resolve_right him
    linarith
  rw [Complex.sq_norm,Complex.normSq_apply]
  nlinarith only [hr, hre,congrArg (fun x:ℝ => x*z.re) hre]


theorem extremalQuartic_monic : extremalQuartic.Monic := by
  apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one 4
  · unfold extremalQuartic
    compute_degree
  · unfold extremalQuartic
    norm_num [coeff_sub,coeff_add,coeff_mul,coeff_X_pow,coeff_X,coeff_one]

theorem extremalQuartic_coeff_zero : extremalQuartic.coeff 0=-1 := by
  norm_num [extremalQuartic,coeff_sub,coeff_add,coeff_mul,coeff_X_pow,coeff_X,coeff_one]

theorem extremalQuartic_derivative_eval (q : ℝ) :
    aeval q extremalQuartic.derivative = 4*q^3-9*q^2+2*q-2 := by
  unfold extremalQuartic
  simp [derivative_sub,derivative_add,derivative_mul,derivative_pow,derivative_X,map_ofNat]
  ring


theorem extremal_root_properties {a c : ℝ}
    (hal : 34114/100000≤a) (hau : a≤34115/100000)
    (hcl : 358434/1000000≤c) (hcu : c≤358435/1000000)
    (hV : V a=0) (hW : W c=0) :
    let q := 1/a
    2<q ∧ q<3 ∧ aeval q extremalQuartic=0 ∧
      aeval q extremalQuartic.derivative≠0 ∧
      ∀ z:ℂ, aeval z extremalQuartic=0 → z≠(q:ℂ) → ‖z‖<1 := by
  let q := 1/a
  let s := 3-q+c
  let t := a/c
  have ha : 0<a := by linarith
  have hc : 0<c := by linarith
  have hql : 29/10<q := by
    dsimp [q]
    apply (lt_div_iff₀ ha).mpr
    linarith
  have hqu : q<3 := by
    dsimp [q]
    apply (div_lt_iff₀ ha).mpr
    linarith
  have htl : 9/10<t := by
    dsimp [t]
    apply (lt_div_iff₀ hc).mpr
    linarith
  have htu : t<1 := by
    dsimp [t]
    apply (div_lt_iff₀ hc).mpr
    linarith
  have hs0 : 0<s := by dsimp [s]; linarith
  have hs1 : s<1/2 := by dsimp [s]; linarith
  have hs2 : s^2≤(1/2:ℝ)^2 := pow_le_pow_left₀ (le_of_lt hs0) (le_of_lt hs1) 2
  have hdisc : s^2<4*t := by linarith
  have hprod : q*c*t=1 := by
    dsimp [q,t]
    field_simp
  have hqroot : q^4-3*q^3+q^2-2*q-1=0 := q_root ha hV
  have hcroot := c_root hW
  refine ⟨by linarith,hqu,?_,?_,?_⟩
  · rw [extremalQuartic_eval_real]
    exact hqroot
  · rw [extremalQuartic_derivative_eval]
    have hpos : 0<q^2*(4*q-9) := mul_pos (by positivity) (by linarith)
    apply ne_of_gt
    nlinarith only [hpos,hql]
  · intro z hz hnq
    rw [extremalQuartic_eval,quartic_factor_eval (by linarith) hc hqroot hcroot hprod] at hz
    rcases mul_eq_zero.mp hz with hz | hz
    · rcases mul_eq_zero.mp hz with hzq | hzc
      · exact False.elim (hnq (sub_eq_zero.mp hzq))
      · have he : z=-(c:ℂ) := eq_neg_of_add_eq_zero_left hzc
        rw [he,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
        linarith
    · have hzz : z^2-(s:ℂ)*z+(t:ℂ)=0 := by
        dsimp [s]
        push_cast
        exact hz
      have hn := quadratic_root_norm hdisc hzz
      nlinarith only [hn,htu,norm_nonneg z]

private theorem roots_norm_product_le (s : Multiset ℂ) (h : ∀ z∈s, ‖z‖≤1) :
    ‖s.prod‖≤1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hz := h z (Multiset.mem_cons_self _ _)
    have hs := ih (fun w hw => h w (Multiset.mem_cons_of_mem hw))
    rw [Multiset.prod_cons,norm_mul]
    calc
      ‖z‖*‖s.prod‖ ≤ ‖z‖*1 := mul_le_mul_of_nonneg_left hs (norm_nonneg _)
      _ ≤ 1 := by simpa using hz

private theorem roots_norm_product_lt (s : Multiset ℂ) (hs : s≠0) (h : ∀ z∈s, ‖z‖<1) :
    ‖s.prod‖<1 := by
  induction s using Multiset.induction_on with
  | empty => exact False.elim (hs rfl)
  | cons z s ih =>
    have hz := h z (Multiset.mem_cons_self _ _)
    have hr := roots_norm_product_le s (fun w hw => (h w (Multiset.mem_cons_of_mem hw)).le)
    rw [Multiset.prod_cons,norm_mul]
    calc
      ‖z‖*‖s.prod‖ ≤ ‖z‖*1 := mul_le_mul_of_nonneg_left hr (norm_nonneg _)
      _ < 1 := by simpa using hz

theorem monic_pisot_minpoly {p : Polynomial ℤ} (hm : p.Monic) {q : ℝ}
    (hroot : aeval q p=0) (hder : aeval q p.derivative≠0)
    (hconst : p.coeff 0≠0)
    (hother : ∀ z:ℂ, aeval z p=0 → z≠(q:ℂ) → ‖z‖<1) :
    minpoly ℤ q=p := by
  have hint : IsIntegral ℤ q := ⟨p,hm,hroot⟩
  obtain ⟨g,hg⟩ := minpoly.isIntegrallyClosed_dvd hint hroot
  have hgm : g.Monic := (minpoly.monic hint).of_mul_monic_left (by rwa [←hg])
  have hgq : aeval q g≠0 := by
    intro hz
    apply hder
    rw [hg,derivative_mul,map_add,map_mul,map_mul,minpoly.aeval,hz]
    ring
  have hgc : g.coeff 0≠0 := by
    intro hz
    apply hconst
    rw [hg,coeff_mul]
    simp [hz]
  let G := g.map (algebraMap ℤ ℂ)
  have hGm : G.Monic := hgm.map _
  have hGne : G≠0 := hGm.ne_zero
  have hroots : ∀ z∈G.roots, ‖z‖<1 := by
    intro z hz
    have hzg : aeval z g=0 := by
      have H := (Polynomial.mem_roots hGne).mp hz
      change G.eval z=0 at H
      simpa [G,Polynomial.eval_map,Polynomial.aeval_def] using H
    have hzp : aeval z p=0 := by rw [hg,map_mul,hzg,mul_zero]
    apply hother z hzp
    intro he
    subst z
    apply hgq
    change aeval ((IsScalarTower.toAlgHom ℤ ℝ ℂ) q) g=0 at hzg
    rw [Polynomial.aeval_algHom_apply] at hzg
    change ((aeval q g : ℝ):ℂ)=0 at hzg
    exact Complex.ofReal_eq_zero.mp hzg
  have hdeg : g.natDegree=0 := by
    by_contra hne
    have hGdeg : G.natDegree=g.natDegree := hgm.natDegree_map _
    have hcard : G.roots.card=G.natDegree := (IsAlgClosed.splits G).natDegree_eq_card_roots.symm
    have hnonempty : G.roots≠0 := by
      intro hz
      rw [hz,Multiset.card_zero,hGdeg] at hcard
      exact hne hcard.symm
    have hprod : ‖G.roots.prod‖<1 := roots_norm_product_lt _ hnonempty hroots
    have hcoeff := (IsAlgClosed.splits G).coeff_zero_eq_prod_roots_of_monic hGm
    have hnorm := congrArg norm hcoeff
    have hnorm' : ‖G.coeff 0‖=‖G.roots.prod‖ := by
      simpa [norm_pow,norm_mul] using hnorm
    have hge : 1≤‖G.coeff 0‖ := by
      have hi := Int.one_le_abs hgc
      change 1≤‖(g.map (algebraMap ℤ ℂ)).coeff 0‖
      rw [coeff_map]
      change 1≤‖(g.coeff 0:ℂ)‖
      rw [Complex.norm_intCast]
      exact_mod_cast hi
    linarith only [hprod,hnorm',hge]
  have hgC : g=C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have hgc1 : g.coeff 0=1 := by
    have H := hgm
    rw [hgC] at H
    change (C (g.coeff 0)).leadingCoeff=1 at H
    rwa [leadingCoeff_C] at H
  have hg1 : g=1 := by rw [hgC,hgc1,C_1]
  rw [hg1,mul_one] at hg
  exact hg.symm

theorem extremal_tightness {a c : ℝ}
    (hal : 34114/100000≤a) (hau : a≤34115/100000)
    (hcl : 358434/1000000≤c) (hcu : c≤358435/1000000)
    (hV : V a=0) (hW : W c=0) :
    ∃ q:ℝ, 2<q ∧ q<3 ∧ OMA.S_arxiv_2010_01511.IsPisot q ∧
      aeval (-(c:ℂ)) (minpoly ℚ q)=0 ∧ ‖-(c:ℂ)‖=c := by
  obtain ⟨hql,hqu,hroot,hder,hother⟩ := extremal_root_properties hal hau hcl hcu hV hW
  let q := 1/a
  have hconst : extremalQuartic.coeff 0≠0 := by rw [extremalQuartic_coeff_zero]; norm_num
  have hmin := monic_pisot_minpoly extremalQuartic_monic hroot hder hconst hother
  have hint : IsIntegral ℤ q := ⟨extremalQuartic,extremalQuartic_monic,hroot⟩
  have hminQ : minpoly ℚ q=extremalQuartic.map (algebraMap ℤ ℚ) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint,hmin]
  have he (z:ℂ) : aeval z (minpoly ℚ q)=aeval z extremalQuartic := by
    rw [hminQ]
    exact Polynomial.aeval_map_algebraMap ℚ z extremalQuartic
  refine ⟨q,hql,hqu,⟨by linarith,hint,fun z hz hne => hother z (by rwa [he] at hz) hne⟩,?_,?_⟩
  · rw [he,extremalQuartic_eval]
    unfold quarticEval
    exact_mod_cast c_root hW
  · rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0<c by linarith)]

end SchurPisot

#print axioms SchurPisot.extremal_parameters_exist
#print axioms SchurPisot.extremal_min_modulus
#print axioms SchurPisot.extremal_tightness
