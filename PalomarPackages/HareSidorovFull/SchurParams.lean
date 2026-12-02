module

public import SchurChain
public import SchurCore

@[expose] public section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open Polynomial
set_option maxHeartbeats 200000
namespace SchurPisot

theorem params_and_value (A B : ℂ[X]) (a b c : ℝ)
    (ha : 1/3 ≤ a) (hb : a ≤ 10/29)
    (hc : 0 < c) (hcc : c < 1)
    (h : RatDisk A B)
    (h0 : A.coeff 0 = (a:ℂ)*B.coeff 0)
    (h1 : A.coeff 1 = (a:ℂ)*B.coeff 1+(g1 a:ℂ)*B.coeff 0)
    (h2 : A.coeff 2 = (a:ℂ)*B.coeff 2+(g1 a:ℂ)*B.coeff 1+(g2 a:ℂ)*B.coeff 0)
    (h3 : A.coeff 3 = (a:ℂ)*B.coeff 3+(g1 a:ℂ)*B.coeff 2+(g2 a:ℂ)*B.coeff 1+(g3 a b:ℂ)*B.coeff 0) :
    |p3 a b| ≤ 1 ∧
    step a c (step (p1 a) c (step (p2 a) c (step (p3 a b) c (-1)))) ≤ rval A B (-c) := by
  have hA : |a| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hp1 : |d0 a| < 1 := by
    simpa [d0,p1,abs_lt] using p1_bounds a ha hb
  have hp2 : |e0 a| < 1 := by
    simpa [e0,p2,abs_lt] using p2_bounds a ha hb
  have ha0 : 1-a^2 ≠ 0 := by
    rw [abs_lt] at hA
    nlinarith
  have haa : a≠0 := by linarith
  have hh : a*(a*2+5)-2 ≠ 0 := by
    have hn := E_neg a ha hb
    -- E_neg certifies 2*a^2+5*a−2 < 0.
    intro hz
    nlinarith
  have hT : a*(a*(a*5+7)-18)+5 ≠ 0 := by
    have hn := T_neg a ha hb; unfold T at hn
    intro hz; nlinarith
  have hU : a*(a*(a*5+17)+8)-5 ≠ 0 := by
    have hn := U_neg a ha hb; unfold U at hn
    intro hz; nlinarith
  obtain ⟨r0,r1,r2⟩ := g_to_d_recurrence a b ha0
  obtain ⟨s0,s1⟩ := d_to_e_recurrence a b ha0 haa hh
  have t0 := e_to_f_recurrence a b haa hh hT hU
  let A1 := stepA A B (a:ℂ)
  let B1 := stepB A B (a:ℂ)
  have H1 : RatDisk A1 B1 := h.next a hA h0
  have h10 : A1.coeff 0 = (d0 a:ℂ)*B1.coeff 0 := prefix_step0 h0 h1 (by exact_mod_cast r0)
  have h11 : A1.coeff 1 = (d0 a:ℂ)*B1.coeff 1+(d1 a:ℂ)*B1.coeff 0 :=
     prefix_step1 h0 h1 h2 (by exact_mod_cast r0) (by exact_mod_cast r1)
  have h12 : A1.coeff 2 = (d0 a:ℂ)*B1.coeff 2+(d1 a:ℂ)*B1.coeff 1+(d2 a b:ℂ)*B1.coeff 0 :=
     prefix_step2 h0 h1 h2 h3 (by exact_mod_cast r0) (by exact_mod_cast r1) (by exact_mod_cast r2)
  let A2 := stepA A1 B1 (d0 a:ℂ)
  let B2 := stepB A1 B1 (d0 a:ℂ)
  have H2 : RatDisk A2 B2 := H1.next (d0 a) hp1 h10
  have h20 : A2.coeff 0 = (e0 a:ℂ)*B2.coeff 0 :=
    prefix_step0 h10 h11 (by exact_mod_cast s0)
  have h21 : A2.coeff 1 = (e0 a:ℂ)*B2.coeff 1+(e1 a b:ℂ)*B2.coeff 0 :=
    prefix_step1 h10 h11 h12 (by exact_mod_cast s0) (by exact_mod_cast s1)
  let A3 := stepA A2 B2 (e0 a:ℂ)
  let B3 := stepB A2 B2 (e0 a:ℂ)
  have H3 : RatDisk A3 B3 := H2.next (e0 a) hp2 h20
  have h30 : A3.coeff 0 = (f0 a b:ℂ)*B3.coeff 0 :=
    prefix_step0 h20 h21 (by exact_mod_cast t0)
  have hp3 : |p3 a b|≤1 := by
    simpa [p3,f0,Jpoly] using H3.param_bound h30
  trace "third coefficients done"
  refine ⟨hp3,?_⟩
  have htc : |-c|<1 := by rwa [abs_neg,abs_of_pos hc]
  have htn : -c≠0 := by linarith
  let rA := rval A1 B1 (-c)
  let rB := rval A2 B2 (-c)
  let rC := rval A3 B3 (-c)
  have hRA : |rA|≤1 := H1.rval_bound htc
  have hRB : |rB|≤1 := H2.rval_bound htc
  have hRC : |rC|≤1 := H3.rval_bound htc
  obtain ⟨rD,hRD,hrD⟩ := H3.lastValue h30 htc htn
  have hr0 : rval A B (-c) = step a c rA := by
    have E := h.recurrence hA h0 htc htn
    change rval A B (-c) = (a+(-c)*rA)/(1+a*(-c)*rA) at E
    unfold step
    simpa only [sub_eq_add_neg,neg_mul,mul_neg,mul_assoc] using E
  have hr1 : rA = step (p1 a) c rB := by
    have E := H1.recurrence hp1 h10 htc htn
    change rA = (d0 a+(-c)*rB)/(1+d0 a*(-c)*rB) at E
    change rA = (d0 a-c*rB)/(1-d0 a*c*rB)
    simpa only [sub_eq_add_neg,neg_mul,mul_neg,mul_assoc] using E
  have hr2 : rB = step (p2 a) c rC := by
    have E := H2.recurrence hp2 h20 htc htn
    change rB = (e0 a+(-c)*rC)/(1+e0 a*(-c)*rC) at E
    change rB = (e0 a-c*rC)/(1-e0 a*c*rC)
    simpa only [sub_eq_add_neg,neg_mul,mul_neg,mul_assoc] using E
  have hr3 : rC = step (p3 a b) c rD := by
    change rC = (f0 a b+(-c)*rD)/(1+f0 a b*(-c)*rD) at hrD
    change rC = (f0 a b-c*rD)/(1-f0 a b*c*rD)
    simpa only [sub_eq_add_neg,neg_mul,mul_neg,mul_assoc] using hrD
  let zC := step (p3 a b) c (-1)
  let zB := step (p2 a) c zC
  let zA := step (p1 a) c zB
  have hzC := step_bounds (p3 a b) c (-1) hp3 hc.le hcc (by norm_num)
  have hp2' : |p2 a|≤1 := by simpa [p2,e0] using hp2.le
  have hp1' : |p1 a|≤1 := by simpa [p1,d0] using hp1.le
  have hzB := step_bounds (p2 a) c zC hp2' hc.le hcc hzC
  have hzA := step_bounds (p1 a) c zB hp1' hc.le hcc hzB
  have c1 : rC ≤ zC := by
    rw [hr3]
    exact step_antitone (p3 a b) c (-1) rD hp3 hc.le hcc (by norm_num) hRD (abs_le.mp hRD).1
  have b1 : zB ≤ rB := by
    rw [hr2]
    exact step_antitone (p2 a) c rC zC hp2' hc.le hcc hRC hzC c1
  have a1 : rA ≤ zA := by
    rw [hr1]
    exact step_antitone (p1 a) c zB rB hp1' hc.le hcc hzB hRB b1
  rw [hr0]
  exact step_antitone a c rA zA hA.le hc.le hcc hRA hzA a1

end SchurPisot
