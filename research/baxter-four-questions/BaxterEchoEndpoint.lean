module
public import BaxterEchoActual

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

lemma choose_packet (M ξ cap:ℝ)(hM:0≤M)(hξ:0<ξ)(hcap:0<cap)(L:ℕ):
    ∃ r:ℕ,packetErr r M≤ξ ∧ shiftError r M L≤ξ ∧ packetAmp r M<cap := by
  let K:=M^2*(5*Real.exp M+1+M)
  let B:=max 1 (max (K/ξ) (max (2*(L:ℝ)*M/ξ) (M/cap)))
  obtain ⟨r,hr⟩:=pow_unbounded_of_one_lt B (by norm_num : (1:ℝ)<2)
  let s:ℝ:=(radius r:ℝ)
  let p:ℝ:=(period r:ℝ)
  have hr':B<s:=by simpa [s,radius] using hr
  have hs:1<s:=(le_max_left _ _).trans_lt hr'
  have hs0:0<s:=by linarith
  have hsk:K/ξ<s:=((le_max_left _ _).trans (le_max_right _ _)).trans_lt hr'
  have hsL:2*(L:ℝ)*M/ξ<s:=((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hr'
  have hsM:M/cap<s:=((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hr'
  have hp:p=2*s^2:=period_radius_real r
  have hps:s≤p:=by
    rw [hp]
    nlinarith [mul_nonneg (show 0≤s by linarith) (show 0≤s-1 by linarith)]
  have hp0:0<p:=hs0.trans_le hps
  have hp2:s≤p^2:=by
    have hpp:1≤p:=hs.le.trans hps
    have h:p≤p^2:=by nlinarith [mul_nonneg hp0.le (sub_nonneg.mpr hpp)]
    exact hps.trans h
  have hK:K/s<ξ:=by
    apply (div_lt_iff₀ hs0).mpr
    have hg:K<s*ξ:=(div_lt_iff₀ hξ).mp hsk
    linarith [show s*ξ=ξ*s by ring]
  have hL:2*(L:ℝ)*M/s<ξ:=by
    apply (div_lt_iff₀ hs0).mpr
    have hg:2*(L:ℝ)*M<s*ξ:=(div_lt_iff₀ hξ).mp hsL
    linarith [show s*ξ=ξ*s by ring]
  have hA:M/s<cap:=by
    apply (div_lt_iff₀ hs0).mpr
    have hg:M<s*cap:=(div_lt_iff₀ hcap).mp hsM
    linarith [show s*cap=cap*s by ring]
  refine ⟨r,(packetErr_le r M hM).trans hK.le,?_,?_⟩
  · unfold shiftError packetAmp
    change (L:ℝ)*(2*(M/p^2)*p)≤ξ
    have he:(L:ℝ)*(2*(M/p^2)*p)=2*(L:ℝ)*M/p:=by field_simp [hp0.ne'] <;> ring
    rw [he]
    exact (div_le_div_of_nonneg_left (by positivity) hs0 hps).trans hL.le
  · unfold packetAmp
    change M/p^2<cap
    exact (div_le_div_of_nonneg_left hM hs0 hp2).trans_lt hA

lemma choose_center (cap δ:ℝ)(hcap:0<cap)(hδ:0<δ)(hδ':δ≤Real.pi/4):
    ∃ L:ℕ, ∃ θ:ℝ, 0≤θ ∧ θ<Real.pi/2 ∧
      (L:ℝ)*θ=Real.pi/2-δ ∧ Real.tan θ<cap := by
  obtain ⟨L,hL⟩:=exists_nat_gt (max 2 (Real.pi/cap))
  have hL2:(2:ℝ)<L:=(le_max_left _ _).trans_lt hL
  have hLcap:Real.pi/cap<(L:ℝ):=(le_max_right _ _).trans_lt hL
  have hLp:0<(L:ℝ):=by linarith
  let θ:ℝ:=(Real.pi/2-δ)/(L:ℝ)
  have hθ:0≤θ:=div_nonneg (by linarith [Real.pi_pos]) hLp.le
  have hθ4:θ≤Real.pi/4 := by
    apply (div_le_iff₀ hLp).mpr
    nlinarith [mul_nonneg (show 0≤Real.pi by exact Real.pi_pos.le) (show 0≤(L:ℝ)-2 by linarith)]
  have hθ':θ<Real.pi/2:=hθ4.trans_lt (by linarith [Real.pi_pos])
  have htotal:(L:ℝ)*θ=Real.pi/2-δ := by
    unfold θ
    field_simp [hLp.ne']
  have htan:Real.tan θ<cap := by
    refine (tan_small_bound θ hθ hθ4).trans_lt ?_
    have hp:Real.pi<cap*(L:ℝ):=by
      have :=(div_lt_iff₀ hcap).mp hLcap
      linarith [show (L:ℝ)*cap=cap*(L:ℝ) by ring]
    apply (lt_of_mul_lt_mul_right _ hLp.le)
    have H:2*θ*(L:ℝ)=Real.pi-2*δ := by calc
      _ =2*((L:ℝ)*θ):=by ring
      _ = _ :=by rw [htotal];ring
    rw [H]
    linarith
  exact ⟨L,θ,hθ,hθ',htotal,htan⟩

/-- Arbitrarily small caps, arbitrary large input l1 mass, and a single
uniform bound on BOTH physical Fourier coefficient norms. This is the
full finite counterexample to the source's Questions 2 and 4. -/
theorem finite_echo_counterexamples (R cap:ℝ)(hR:0<R)(hcap:0<cap):
    ∃ L:List (ℤ × ℂ),OrderedL L ∧
      (∀ x∈L,‖x.2‖<cap) ∧ R<listMass L ∧
      FiniteOuter (finiteProduct .compact L).a ∧
      pairNorm (finiteProduct .compact L)≤centralBound+1 := by
  let M:=R+1
  have hM:1≤M:=by dsimp [M];linarith
  have hM0:0<M:=by linarith
  let δ:=min (Real.pi/4) (1/(16*M))
  have hδ:0<δ:=lt_min (by positivity) (by positivity)
  have hδ':δ≤Real.pi/4:=min_le_left _ _
  have hδM:δ≤1/(16*M):=min_le_right _ _
  let τ:=Real.sin δ
  have hτ:0<τ:=Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  have hτ1:τ≤1:=Real.sin_le_one _
  have htτ:4*M*τ≤1/4 := by
    have ht:τ≤1/(16*M):=(Real.sin_le hδ.le).trans hδM
    have H: τ*(16*M)≤1:=(le_div_iff₀ (by positivity : 0<16*M)).mp ht
    nlinarith
  obtain ⟨L,θ,hθ,hθ',htotal,htan⟩:=choose_center cap δ hcap hδ hδ'
  have htotal':(L:ℝ)*θ≤Real.pi/2:=by linarith
  have hcos:Real.cos ((L:ℝ)*θ)=τ:=by rw [htotal,Real.cos_pi_div_two_sub]
  let C:=centralBound
  have hC:0<C:=centralBound_pos
  have hC1:1≤C:=by unfold C centralBound;simpa using Real.exp_le_exp.mpr (show 0≤Real.pi/2 by positivity)
  let ξ:=τ/(1000*C*(1+M))
  have hξ:0<ξ:=by unfold ξ;positivity
  have hd:0<1000*C*(1+M):=by positivity
  have hxid:(1000*C*(1+M))*ξ=τ := by unfold ξ;field_simp [hd.ne']
  have hξ1:ξ≤1 := by
    apply (div_le_iff₀ hd).mpr
    have hC2:C≤C*(1+M):=by
      simpa using mul_le_mul_of_nonneg_left (show 1≤1+M by linarith) hC.le
    nlinarith
  obtain ⟨r,hE,hS,hA⟩:=choose_packet M ξ cap hM0.le hξ hcap L
  let E:=packetErr r M
  let S:=shiftError r M L
  have hE1:E≤1:=hE.trans hξ1
  have hsmall:250*C*(1+M)*ξ=τ/4 := by
    calc
      _ = ((1000*C*(1+M))*ξ)/4:=by ring
      _ = _:=by rw [hxid]
  have hdiag:diagError C M E S≤τ/4 := by
    unfold diagError
    calc
      _ ≤ C*((7+9*M)*ξ+4*ξ) := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        exact add_le_add (mul_le_mul_of_nonneg_left hE (by positivity)) (mul_le_mul_of_nonneg_left hS (by norm_num))
      _ = ((11+9*M)*C)*ξ:=by ring
      _ ≤ (250*C*(1+M))*ξ:=by
        apply mul_le_mul_of_nonneg_right _ hξ.le
        have H:=mul_le_mul_of_nonneg_right (show 11+9*M≤250*(1+M) by linarith) hC.le
        linarith [show 250*(1+M)*C=250*C*(1+M) by ring]
      _ = _:=hsmall
  have hoff:offError C M E S τ≤1/2 := by
    unfold offError
    have H:C*(10*E+4*S)≤τ/4 := calc
      _ ≤ C*(10*ξ+4*ξ):=mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hE (by norm_num)) (mul_le_mul_of_nonneg_left hS (by norm_num))) hC.le
      _ = (14*C)*ξ:=by ring
      _ ≤ (250*C*(1+M))*ξ:=by
        apply mul_le_mul_of_nonneg_right _ hξ.le
        have H:=mul_le_mul_of_nonneg_right (show (14:ℝ)≤250*(1+M) by linarith) hC.le
        linarith [show 250*(1+M)*C=250*C*(1+M) by ring]
      _ = _:=hsmall
    linarith
  obtain ⟨hda,hdb⟩:=echo_actual_errors r L M θ hM hθ hθ' htotal' hE1
  rw [hcos] at hdb
  have ha:Wnorm ((echoTransform r M θ L).a-(centralPair (period r) θ L).a)≤τ/4:=hda.trans hdiag
  have hb:Wnorm ((echoTransform r M θ L).b-(centralPair (period r) θ L).b)≤1/2:=hdb.trans hoff
  have hout:=echo_outer r L M θ hθ hθ' htotal' (τ/4) (by rw [hcos];linarith) ha
  have hnorm:=echo_norm_final r L M θ hθ hθ' htotal' (τ/4) (1/2) ha hb
  refine ⟨echoPotential r M θ L,echo_order _ _ _ _,echo_peak _ _ _ _ hM0.le hθ hθ' cap hA htan,?_,hout,?_⟩
  · exact (by dsimp [M];linarith : R<2*M).trans_le (echo_mass _ _ _ _ hM0.le)
  · change pairNorm (echoTransform r M θ L)≤centralBound+1
    linarith

/-- Question 2, in the original transfer-matrix normalization, is false. -/
theorem question2_false :
    ¬ ∃ C:ℝ, ∀ L:List (ℤ × ℂ),OrderedL L→FiniteOuter (finiteProduct .compact L).a→
      listMass L≤C*pairNorm (finiteProduct .compact L) := by
  rintro ⟨C,hC⟩
  let K:=centralBound+1
  have hK:0<K:=by unfold K;linarith [centralBound_pos]
  obtain ⟨L,ho,_,hM,ha,hn⟩:=finite_echo_counterexamples (|C| *K+1) 1 (by positivity) (by norm_num)
  have h:=hC L ho ha
  have hbound:C*pairNorm (finiteProduct .compact L)≤|C| *K :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (pairNorm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hn (abs_nonneg _))
  linarith

/-- Question 4 fails for every positive fixed input-amplitude cap
(in particular each 1-eta with 0<eta<1). -/
theorem question4_false (cap:ℝ)(hcap:0<cap):
    ¬ ∃ C:ℝ, ∀ L:List (ℤ × ℂ),OrderedL L→
      (∀x∈L,‖x.2‖<cap)→FiniteOuter (finiteProduct .compact L).a→
      listMass L≤C*Wnorm (finiteProduct .compact L).b := by
  rintro ⟨C,hC⟩
  let K:=centralBound+1
  have hK:0<K:=by unfold K;linarith [centralBound_pos]
  obtain ⟨L,ho,hcap',hM,ha,hn⟩:=finite_echo_counterexamples (|C| *K+1) cap (by positivity) hcap
  have h:=hC L ho hcap' ha
  have hb:Wnorm (finiteProduct .compact L).b≤K:=by
    unfold pairNorm at hn
    linarith [Wnorm_nonneg (finiteProduct .compact L).a]
  have hbound:C*Wnorm (finiteProduct .compact L).b≤|C| *K :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Wnorm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
  linarith

#print axioms finite_echo_counterexamples
#print axioms question2_false
#print axioms question4_false
end BaxterNLFT
end
