module
public import BaxterGridCollapse

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

lemma Wnorm_from_difference (P Q:Laurent):Wnorm P≤Wnorm (P-Q)+Wnorm Q := by
  have h:=Wnorm_add (P-Q) Q
  rwa [sub_add_cancel] at h

lemma Wnorm_diff_symm (P Q:Laurent):Wnorm (P-Q)=Wnorm (Q-P) := by
  rw [show P-Q= -(Q-P) by ring,Wnorm_neg]

lemma Wnorm_square_difference (P Q:Laurent):
    Wnorm (P*P-Q*Q)≤Wnorm (P-Q)*(Wnorm P+Wnorm Q) := by
  rw [show P*P-Q*Q=(P-Q)*(P+Q) by ring]
  exact (Wnorm_mul _ _).trans (mul_le_mul_of_nonneg_left (Wnorm_add _ _) (Wnorm_nonneg _))

lemma Wnorm_reflect_difference (P Q:Laurent):
    Wnorm (P*reflect P-Q*reflect Q)≤Wnorm (P-Q)*(Wnorm P+Wnorm Q) := by
  rw [show P*reflect P-Q*reflect Q=(P-Q)*reflect P+Q*reflect (P-Q) by rw [reflect_sub];ring]
  refine (Wnorm_add _ _).trans ?_
  have h1:=Wnorm_mul (P-Q) (reflect P)
  have h2:=Wnorm_mul Q (reflect (P-Q))
  rw [Wnorm_reflect] at h1 h2
  exact (add_le_add h1 h2).trans_eq (by ring)

/-- Genuine compact determinant and palindrome jointly control both
conjugated and non-conjugated packet squares. -/
theorem packet_squares (H:LoopPair)(V:Laurent)(t:ℤ)(M E:ℝ)
    (hM:1≤M)(hE:0≤E)(hE1:E≤1)(hD:pairDet .compact H=1)
    (hV:Wnorm V≤M)(hpal:reflect V=shift t V)
    (happrox:Wnorm (H.a-1)+Wnorm (H.b-V)≤E):
    Wnorm H.a≤2 ∧ Wnorm H.b≤2*M ∧
      Wnorm (H.a*H.a-1)≤3*E ∧ Wnorm (H.a*reflect H.a-1)≤3*E ∧
      Wnorm (H.b*reflect H.b)≤3*E ∧ Wnorm (H.b*H.b)≤9*M*E := by
  let a:=H.a
  let b:=H.b
  change Wnorm (a-1)+Wnorm (b-V)≤E at happrox
  have ha:Wnorm (a-1)≤E:=by linarith [Wnorm_nonneg (b-V)]
  have hb:Wnorm (b-V)≤E:=by linarith [Wnorm_nonneg (a-1)]
  have ha2:Wnorm a≤2:=by
    linarith [Wnorm_from_difference a 1,Wnorm_one]
  have hb2:Wnorm b≤2*M:=by linarith [Wnorm_from_difference b V]
  have hA:Wnorm (a*a-1)≤3*E := by
    have hh:=Wnorm_square_difference a 1
    rw [one_mul,Wnorm_one] at hh
    have h:=mul_le_mul ha (show Wnorm a+1≤3 by linarith) (by linarith [Wnorm_nonneg a] : 0≤Wnorm a+1) hE
    linarith
  have hAr:Wnorm (a*reflect a-1)≤3*E := by
    have hh:=Wnorm_reflect_difference a 1
    rw [reflect_one,one_mul,Wnorm_one] at hh
    have h:=mul_le_mul ha (show Wnorm a+1≤3 by linarith) (by linarith [Wnorm_nonneg a] : 0≤Wnorm a+1) hE
    linarith
  have hdet:a*reflect a+b*reflect b=1 := by
    have hh:pairDet .compact H=a*reflect a+b*reflect b:=by simp [pairDet,a,b]
    rwa [←hh]
  have hbr:Wnorm (b*reflect b)≤3*E := by
    have he:b*reflect b= -(a*reflect a-1) := by
      calc
        _ = (a*reflect a+b*reflect b)-a*reflect a:=by ring
        _ = _ := by rw [hdet];ring
    rw [he,Wnorm_neg]
    exact hAr
  have hVr:Wnorm (V*reflect V)≤6*M*E := by
    have hv:=Wnorm_reflect_difference V b
    rw [Wnorm_diff_symm V b] at hv
    have hg:Wnorm (V*reflect V-b*reflect b)≤E*(3*M):=
      hv.trans (mul_le_mul hb (by linarith) (add_nonneg (Wnorm_nonneg _) (Wnorm_nonneg _)) hE)
    have hsum:=Wnorm_from_difference (V*reflect V) (b*reflect b)
    have hmE:=mul_le_mul_of_nonneg_right hM hE
    nlinarith
  have hVs:Wnorm (V*V)≤6*M*E := by rw [palindrome_square_norm V t hpal];exact hVr
  have hbs:Wnorm (b*b)≤9*M*E := by
    have hh:=Wnorm_square_difference b V
    have hg:Wnorm (b*b-V*V)≤E*(3*M):=
      hh.trans (mul_le_mul hb (by linarith) (add_nonneg (Wnorm_nonneg _) (Wnorm_nonneg _)) hE)
    have hsum:=Wnorm_from_difference (b*b) (V*V)
    nlinarith
  exact ⟨ha2,hb2,hA,hAr,hbr,hbs⟩

def echoPair (H G:LoopPair):LoopPair :=
  pairMul .compact (pairMul .compact H G) (mirrorPair H)

/-- Exact three-piece product algebra. -/
lemma echo_diag (H G:LoopPair):
    (echoPair H G).a=H.a*H.a*G.a+H.a*(H.b*(G.b-reflect G.b))+H.b*H.b*reflect G.a := by
  simp [echoPair,pairMul,mirrorPair]
  ring

lemma echo_offdiag (H G:LoopPair):
    (echoPair H G).b=H.a*reflect H.a*G.b+reflect H.a*(H.b*reflect G.a)-
      H.a*(G.a*reflect H.b)+H.b*reflect H.b*reflect G.b := by
  simp [echoPair,pairMul,mirrorPair]
  ring

def diagError (C M E S:ℝ):ℝ:=C*((7+9*M)*E+4*S)
def offError (C M E S τ:ℝ):ℝ:=C*(10*E+4*S)+4*M*τ

/-- Quantitative true echo suppression. All multiplier estimates come
from actual Fourier coefficient support and the physical determinant. -/
theorem echo_error (H G:LoopPair)(V:Laurent)(t:ℤ)(p L:ℕ)(C M E S τ u:ℝ)
    (hC:0≤C)(hM:1≤M)(hE:0≤E)(hE1:E≤1)(hS:0≤S)(hτ:0≤τ)
    (hD:pairDet .compact H=1)(hVG:Wnorm V≤M)(hpal:reflect V=shift t V)
    (happrox:Wnorm (H.a-1)+Wnorm (H.b-V)≤E)
    (hshift:∀ j:ℤ,j.natAbs≤L→Wnorm (shift (j*(p:ℤ)) V-V)≤S)
    (hG:pairNorm G≤C)(hGa:GridSupport p L G.a)(hGb:GridSupport p L G.b)
    (hvalA:evalL G.a 1 one_ne_zero=(τ:ℂ))(hvalB:evalL G.b 1 one_ne_zero=(u:ℂ)):
    Wnorm ((echoPair H G).a-G.a)≤diagError C M E S ∧
      Wnorm ((echoPair H G).b-G.b)≤offError C M E S τ := by
  let a:=H.a
  let b:=H.b
  let c:=G.a
  let d:=G.b
  change Wnorm (a-1)+Wnorm (b-V)≤E at happrox
  change Wnorm c+Wnorm d≤C at hG
  obtain ⟨ha,hb,hA,hAr,hbr,hbs⟩:=packet_squares H V t M E hM hE hE1 hD hVG hpal happrox
  have hbd:Wnorm (b-V)≤E:=by linarith [Wnorm_nonneg (a-1)]
  have hc:Wnorm c≤C:=by linarith [Wnorm_nonneg d]
  have hd:Wnorm d≤C:=by linarith [Wnorm_nonneg c]
  have hdiff:Wnorm (d-reflect d)≤2*C:=by have :=Wnorm_sub d (reflect d);rw [Wnorm_reflect] at this;linarith
  have hdiff_val:evalL (d-reflect d) 1 one_ne_zero=0 := by
    rw [eval_sub,eval_reflect d 1 (by simp)]
    change evalL G.b 1 one_ne_zero-star (evalL G.b 1 one_ne_zero)=0
    rw [hvalB,show star (u:ℂ)=(u:ℂ) by simp,sub_self]
  have h1:Wnorm (b*(d-reflect d))≤2*C*(E+S) := by
    have h:=grid_packet_bound p L (d-reflect d) V b E S M
      (gridSupport_sub hGb (gridSupport_reflect hGb)) hshift hbd hVG
    rw [hdiff_val,norm_zero,zero_mul,add_zero] at h
    rw [mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_right hdiff (by linarith))
  have h2:Wnorm (b*reflect c)≤C*(E+S)+M*τ := by
    have h:=grid_packet_bound p L (reflect c) V b E S M (gridSupport_reflect hGa) hshift hbd hVG
    rw [Wnorm_reflect,eval_reflect c 1 (by simp),norm_star] at h
    change Wnorm (reflect c*b)≤Wnorm c*(E+S)+‖evalL G.a 1 one_ne_zero‖*M at h
    rw [hvalA,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hτ] at h
    rw [mul_comm]
    refine h.trans ?_
    have hh:=mul_le_mul_of_nonneg_right hc (by linarith : 0≤E+S)
    linarith [show τ*M=M*τ by ring]
  have h3:Wnorm (c*reflect b)≤C*(E+S)+M*τ := by
    have h:=grid_packet_reflect_bound p L c V b E S M hGa hshift hbd hVG
    change Wnorm (c*reflect b)≤Wnorm c*(E+S)+‖evalL G.a 1 one_ne_zero‖*M at h
    rw [hvalA,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hτ] at h
    refine h.trans ?_
    have hh:=mul_le_mul_of_nonneg_right hc (by linarith : 0≤E+S)
    linarith [show τ*M=M*τ by ring]
  constructor
  · rw [echo_diag]
    change Wnorm (a*a*c+a*(b*(d-reflect d))+b*b*reflect c-c)≤_
    rw [show a*a*c+a*(b*(d-reflect d))+b*b*reflect c-c=
      (a*a-1)*c+a*(b*(d-reflect d))+(b*b)*reflect c by ring]
    refine (Wnorm_add _ _).trans ((add_le_add (Wnorm_add _ _) le_rfl).trans ?_)
    have hA1:Wnorm ((a*a-1)*c)≤3*E*C:=
      (Wnorm_mul _ _).trans (mul_le_mul hA hc (Wnorm_nonneg _) (by positivity))
    have hA2:Wnorm (a*(b*(d-reflect d)))≤2*(2*C*(E+S)):=
      (Wnorm_mul _ _).trans (mul_le_mul ha h1 (Wnorm_nonneg _) (by norm_num))
    have hA3:Wnorm (b*b*reflect c)≤9*M*E*C:=by
      refine (Wnorm_mul _ _).trans ?_
      rw [Wnorm_reflect]
      exact mul_le_mul hbs hc (Wnorm_nonneg _) (by positivity)
    exact (add_le_add (add_le_add hA1 hA2) hA3).trans_eq (by unfold diagError;ring)
  · rw [echo_offdiag]
    change Wnorm (a*reflect a*d+reflect a*(b*reflect c)-a*(c*reflect b)+b*reflect b*reflect d-d)≤_
    rw [show a*reflect a*d+reflect a*(b*reflect c)-a*(c*reflect b)+b*reflect b*reflect d-d=
      (a*reflect a-1)*d+reflect a*(b*reflect c)-a*(c*reflect b)+(b*reflect b)*reflect d by ring]
    refine (Wnorm_add _ _).trans ((add_le_add (Wnorm_sub _ _) le_rfl).trans
      ((add_le_add (add_le_add (Wnorm_add _ _) le_rfl) le_rfl).trans ?_))
    have hB1:Wnorm ((a*reflect a-1)*d)≤3*E*C:=
      (Wnorm_mul _ _).trans (mul_le_mul hAr hd (Wnorm_nonneg _) (by positivity))
    have hB2:Wnorm (reflect a*(b*reflect c))≤2*(C*(E+S)+M*τ):=by
      refine (Wnorm_mul _ _).trans ?_
      rw [Wnorm_reflect]
      exact mul_le_mul ha h2 (Wnorm_nonneg _) (by norm_num)
    have hB3:Wnorm (a*(c*reflect b))≤2*(C*(E+S)+M*τ):=
      (Wnorm_mul _ _).trans (mul_le_mul ha h3 (Wnorm_nonneg _) (by norm_num))
    have hB4:Wnorm (b*reflect b*reflect d)≤3*E*C:=by
      refine (Wnorm_mul _ _).trans ?_
      rw [Wnorm_reflect]
      exact mul_le_mul hbr hd (Wnorm_nonneg _) (by positivity)
    exact (add_le_add (add_le_add (add_le_add hB1 hB2) hB3) hB4).trans_eq (by unfold offError;ring)

#print axioms packet_squares
#print axioms echo_diag
#print axioms echo_offdiag
#print axioms echo_error
end BaxterNLFT
end
