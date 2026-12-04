module
public import BaxterPalBank
public import NLFTRawApprox

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

lemma shift_add_poly (k:ℤ)(p q:Laurent):shift k (p+q)=shift k p+shift k q:=by simp [shift,mul_add]
lemma shift_sub_poly (k:ℤ)(p q:Laurent):shift k (p-q)=shift k p-shift k q:=by simp [shift,mul_sub]
lemma shift_sum (k:ℤ){ι:Type*}(S:Finset ι)(f:ι→Laurent):
    shift k (∑ j ∈ S,f j)=∑ j ∈ S,shift k (f j):=by simp [shift,Finset.mul_sum]

lemma bank_poly_period (r q:ℕ):
    polyPart (bankF r) ((q*(period r):ℕ):ℤ) (period r)=
      shift ((q*(period r):ℕ):ℤ) (bankPoly r) := by
  have h:=polyPart_shift (bankF r) 0 ((q*(period r):ℕ):ℤ) (period r) (bankF r)
    (fun k=>by push_cast;exact bankF_period r k q)
  rw [zero_add,bank_actual] at h
  exact h

lemma bank_quad_period (r q:ℕ):
    quadPart (bankF r) ((q*(period r):ℕ):ℤ) (period r)=quadPart (bankF r) 0 (period r) := by
  have h:=quadPart_shift (bankF r) 0 ((q*(period r):ℕ):ℤ) (period r) (bankF r)
    (fun k=>by push_cast;exact bankF_period r k q)
  simpa using h

lemma bank_poly_repeat (r q:ℕ):
    polyPart (bankF r) 0 (q*period r)=
      ∑ j ∈ Finset.range q,shift ((j*(period r):ℕ):ℤ) (bankPoly r) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul,polyPart_add,zero_add,ih,bank_poly_period,Finset.sum_range_succ]

lemma bank_cross_bound (r q:ℕ):
    Wnorm (polyPart (bankF r) 0 (q*period r)*
      reflect (polyPart (bankF r) ((q*(period r):ℕ):ℤ) (period r)))≤
      (q:ℝ)*Wnorm (bankPoly r*reflect (bankPoly r)) := by
  rw [bank_poly_repeat,bank_poly_period,reflect_shift,Finset.sum_mul]
  refine (Wnorm_sum _ _).trans_eq ?_
  simp_rw [shift_mul,Wnorm_shift]
  simp [nsmul_eq_mul]

lemma bank_quad_full_bound (r q:ℕ):
    Wnorm (quadPart (bankF r) 0 (q*period r))≤
      (q:ℝ)^2*Wnorm (bankPoly r*reflect (bankPoly r)) := by
  let C:=Wnorm (bankPoly r*reflect (bankPoly r))
  have hC:0≤C:=Wnorm_nonneg _
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul,quadPart_add,zero_add,bank_quad_period]
    have hp:Wnorm (quadPart (bankF r) 0 (period r))≤C := by
      have h:=quadPart_norm_le (bankF r) 0 (period r)
      rw [bank_actual] at h
      exact h
    have ht:=bank_cross_bound r q
    refine (Wnorm_sub _ _).trans ((add_le_add (Wnorm_add _ _) le_rfl).trans ?_)
    change Wnorm (quadPart (bankF r) 0 (q*period r))+Wnorm (quadPart (bankF r) 0 (period r))+
      Wnorm (polyPart (bankF r) 0 (q*period r)*
          reflect (polyPart (bankF r) ((q*period r:ℕ):ℤ) (period r)))≤_
    refine (add_le_add (add_le_add ih hp) ht).trans ?_
    push_cast
    change (q:ℝ)^2*C+C+(q:ℝ)*C≤((q:ℝ)+1)^2*C
    have hq:0≤(q:ℝ)*C:=mul_nonneg (by positivity) hC
    linarith [show ((q:ℝ)+1)^2*C=((q:ℝ)^2+2*q+1)*C by ring,
      show ((q:ℝ)^2+2*q+1)*C=(q:ℝ)^2*C+2*(q:ℝ)*C+C by ring]

lemma bank_lin_norm (r:ℕ)(lo:ℤ)(n:ℕ):
    Wnorm (polyPart (bankF r) lo n)≤n := by
  refine (polyPart_norm_le _ _ _).trans_eq ?_
  simp [blockMass]

lemma bank_quad_crude (r:ℕ)(lo:ℤ)(n:ℕ):
    Wnorm (quadPart (bankF r) lo n)≤(n:ℝ)^2 := by
  refine (quadPart_norm_le _ _ _).trans ((Wnorm_mul _ _).trans ?_)
  rw [Wnorm_reflect,pow_two]
  exact mul_le_mul (bank_lin_norm _ _ _) (bank_lin_norm _ _ _) (Wnorm_nonneg _) (by positivity)

/-- Uniform actual quadratic cancellation of every prefix, including
the incomplete last period. Only completed periods use autocorrelation. -/
theorem bank_quad_prefix_bound (r n:ℕ)(hn:n≤(period r)^2):
    Wnorm (quadPart (bankF r) 0 n)≤
      (8*(radius r:ℝ)+2)*(period r:ℝ)^3 := by
  let p:=period r
  let q:=n/p
  let t:=n%p
  have hp:0<p:=period_pos r
  have hq:q≤p:=Nat.div_le_of_le_mul (by simpa [p,pow_two] using hn)
  have ht:t<p:=Nat.mod_lt _ hp
  have he:n=q*p+t:=by dsimp [q,t];rw [mul_comm];exact (Nat.div_add_mod n p).symm
  have hqR:(q:ℝ)≤p:=by exact_mod_cast hq
  have htR:(t:ℝ)≤p:=by exact_mod_cast ht.le
  have hpp:(1:ℝ)≤p:=by exact_mod_cast hp
  have hfull:=bank_quad_full_bound r q
  have hauto:=bank_auto_bound r
  rw [he,quadPart_add,zero_add]
  have hsmall:=bank_quad_crude r ((q*p:ℕ):ℤ) t
  have hcross:
      Wnorm (polyPart (bankF r) 0 (q*p)*reflect (polyPart (bankF r) ((q*p:ℕ):ℤ) t))
        ≤(q:ℝ)*(p:ℝ)*(t:ℝ) := by
    refine (Wnorm_mul _ _).trans ?_
    rw [Wnorm_reflect,←Nat.cast_mul]
    exact mul_le_mul (bank_lin_norm _ _ _) (bank_lin_norm _ _ _) (Wnorm_nonneg _) (by positivity)
  refine (Wnorm_sub _ _).trans ((add_le_add (Wnorm_add _ _) le_rfl).trans ?_)
  change Wnorm (quadPart (bankF r) 0 (q*p))+Wnorm (quadPart (bankF r) ((q*p:ℕ):ℤ) t)+
    Wnorm (polyPart (bankF r) 0 (q*p)*reflect (polyPart (bankF r) ((q*p:ℕ):ℤ) t))≤_
  have hC:0≤Wnorm (bankPoly r*reflect (bankPoly r)):=Wnorm_nonneg _
  have hq2:(q:ℝ)^2≤(p:ℝ)^2:=pow_le_pow_left₀ (by positivity) hqR 2
  have h1:Wnorm (quadPart (bankF r) 0 (q*p))≤(p:ℝ)^2*(8*(p:ℝ)*(radius r:ℝ)) :=
    hfull.trans (mul_le_mul hq2 hauto hC (by positivity))
  have h2:Wnorm (quadPart (bankF r) ((q*p:ℕ):ℤ) t)≤(p:ℝ)^2 :=
    hsmall.trans (pow_le_pow_left₀ (by positivity) htR 2)
  have h3:Wnorm (polyPart (bankF r) 0 (q*p)*reflect (polyPart (bankF r) ((q*p:ℕ):ℤ) t))
      ≤(p:ℝ)^3 := by
    refine hcross.trans ?_
    rw [pow_succ,pow_two]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hqR (by positivity)) htR (by positivity) (by positivity)
  have h4:(p:ℝ)^2≤(p:ℝ)^3 := by
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hpp (sq_nonneg (p:ℝ))]
  refine (add_le_add (add_le_add h1 h2) h3).trans ?_
  change (p:ℝ)^2*(8*(p:ℝ)*(radius r:ℝ))+(p:ℝ)^2+(p:ℝ)^3≤(8*(radius r:ℝ)+2)*(p:ℝ)^3
  linarith [show (8*(radius r:ℝ)+2)*(p:ℝ)^3=
    (p:ℝ)^2*(8*(p:ℝ)*(radius r:ℝ))+2*(p:ℝ)^3 by ring]

def packetLen (r:ℕ):ℕ := (period r)^2
def packetAmp (r:ℕ)(M:ℝ):ℝ := M/(period r:ℝ)^2
def packetF (r:ℕ)(M:ℝ)(k:ℤ):ℂ := (packetAmp r M:ℂ)*bankF r k
def packetLinear (r:ℕ)(M:ℝ):Laurent := polyPart (packetF r M) 0 (packetLen r)
def packetPair (r:ℕ)(M:ℝ):LoopPair := block .compact (packetF r M) 0 (packetLen r)
def packetErr (r:ℕ)(M:ℝ):ℝ :=
  (packetAmp r M)^2*(8*(radius r:ℝ)+2)*(period r:ℝ)^3*Real.exp M+
    (packetLen r:ℝ)*(packetAmp r M)^2*(1+M)

lemma packetAmp_nonneg (r:ℕ)(M:ℝ)(hM:0≤M):0≤packetAmp r M:=by unfold packetAmp;positivity

lemma packetF_norm (r:ℕ)(M:ℝ)(hM:0≤M)(k:ℤ):
    ‖packetF r M k‖=packetAmp r M := by
  simp [packetF,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (packetAmp_nonneg r M hM)]

lemma packetLen_amp (r:ℕ)(M:ℝ):(packetLen r:ℝ)*packetAmp r M=M := by
  unfold packetLen packetAmp
  push_cast
  have hp:(period r:ℝ)≠0:=by exact_mod_cast (period_pos r).ne'
  field_simp [hp]

lemma packetLin_norm (r:ℕ)(M:ℝ)(hM:0≤M):Wnorm (packetLinear r M)≤M := by
  unfold packetLinear
  exact (polyPart_norm_le _ _ _).trans ((uniform_mass_le _ _ _ _ (fun i hi=>le_of_eq (packetF_norm r M hM _))).trans_eq (packetLen_amp r M))

lemma packetMass (r:ℕ)(M:ℝ)(hM:0≤M):
    blockMass (packetF r M) 0 (packetLen r)=M := by
  unfold blockMass
  simp_rw [packetF_norm r M hM]
  simp [nsmul_eq_mul,packetLen_amp]

theorem packet_approx (r:ℕ)(M:ℝ)(hM:0≤M):
    Wnorm ((packetPair r M).a-1)+Wnorm ((packetPair r M).b-packetLinear r M)≤packetErr r M := by
  let c:=packetAmp r M
  let η:=c^2*(8*(radius r:ℝ)+2)*(period r:ℝ)^3
  have hc:0≤c:=packetAmp_nonneg r M hM
  have hη:0≤η:=by positivity
  have hF:∀ i:ℕ,i<packetLen r→‖packetF r M (0+(i:ℤ))‖≤c := fun i hi=>le_of_eq (packetF_norm r M hM _)
  have hQ:∀ n:ℕ,n≤packetLen r→Wnorm (quadPart (packetF r M) 0 n)≤η := by
    intro n hn
    change Wnorm (quadPart (fun j=>(c:ℂ)*bankF r j) 0 n)≤η
    rw [quadPart_scale_real]
    refine (Wnorm_scalar_mul_le _ _).trans ?_
    rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
    simpa only [η,mul_assoc] using mul_le_mul_of_nonneg_left (bank_quad_prefix_bound r n hn) (sq_nonneg c)
  have h:=block_approx_linear (packetF r M) 0 (packetLen r) c η hc hη hF hQ
  have hm:(packetLen r:ℝ)*c=M:=packetLen_amp r M
  rw [hm] at h
  change _≤packetErr r M
  exact h

/-- Explicit Archimedean uniform bound, no floating-point approximation. -/
theorem packetErr_le (r:ℕ)(M:ℝ)(hM:0≤M):
    packetErr r M≤M^2*(5*Real.exp M+1+M)/(radius r:ℝ) := by
  let s:ℝ:=(radius r:ℝ)
  let p:ℝ:=(period r:ℝ)
  have hs:1≤s:=by
    change (1:ℝ)≤(radius r:ℝ)
    exact_mod_cast Nat.succ_le_iff.mpr (radius_pos r)
  have hp:0<p:=by
    change (0:ℝ)<(period r:ℝ)
    exact_mod_cast period_pos r
  have hr:p=2*s^2:=period_radius_real r
  unfold packetErr packetAmp packetLen
  push_cast
  change (M/p^2)^2*(8*s+2)*p^3*Real.exp M+p^2*(M/p^2)^2*(1+M)≤_
  have he₁:(M/p^2)^2*(8*s+2)*p^3= M^2*(8*s+2)/p:=by field_simp <;> ring
  have he₂:p^2*(M/p^2)^2=M^2/p^2:=by field_simp <;> ring
  rw [he₁,he₂]
  have ha:(8*s+2)/p≤5/s := by
    apply (div_le_div_iff₀ hp (by linarith : 0<s)).mpr
    rw [hr]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0≤s by linarith)]
  have hb:1/p^2≤1/s := by
    apply one_div_le_one_div_of_le (by linarith)
    rw [hr]
    have hss:s≤s^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0≤s by linarith)]
    have hs2:1≤s^2:=one_le_pow₀ hs
    nlinarith [mul_le_mul_of_nonneg_right hs2 (sq_nonneg s)]
  have hA: M^2*(8*s+2)/p*Real.exp M ≤ M^2*(5/s)*Real.exp M := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (sq_nonneg M)) (Real.exp_nonneg _)
  have hB:M^2/p^2*(1+M)≤M^2*(1/s)*(1+M) := by
    rw [show M^2/p^2=M^2*(1/p^2) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (sq_nonneg M)) (by positivity)
  refine (add_le_add hA hB).trans_eq ?_
  dsimp [s]
  ring

#print axioms bank_quad_prefix_bound
#print axioms packetMass
#print axioms packet_approx
#print axioms packetErr_le
end BaxterNLFT
end
