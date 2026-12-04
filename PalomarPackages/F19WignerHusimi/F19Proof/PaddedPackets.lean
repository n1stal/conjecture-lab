module
public import F19Proof.PacketScalar
public import F19Proof.PhysicalSum
@[expose] public section
namespace F19
noncomputable section
open MeasureTheory Complex Finset
open scoped BigOperators ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 600000

/-- Further vacuum coordinates are inserted before the three equal chirps.
Translations in coordinate zero remain literal physical translations. -/
def profile (n:ℕ)(j:Fin 12):Fin (n+3)→ℂ:=
  match n with
  | 0=>fun _=>zParam sValue (angle j)
  | n+1=>Fin.cons 1 (profile n j)

def paddedPacket (n:ℕ)(j:Fin 12):Wave (n+3):=tensorChirp (profile n j)
def shiftR (n:ℕ)(R:ℝ)(j:Fin 12):Pos (n+3):=fun i=>if i=0 then R*(3:ℝ)^j.val else 0
def movedPacket (n:ℕ)(R:ℝ)(j:Fin 12):Wave (n+3):=waveTranslate (shiftR n R j) (paddedPacket n j)
def sumPacket (n:ℕ)(R:ℝ):Wave (n+3):=fun y=>∑j,movedPacket n R j y

theorem profile_pos (n:ℕ)(j:Fin 12)(i:Fin (n+3)):0<(profile n j i).re:=by
  induction n with
  | zero=>exact zParam_pos j
  | succ n ih=>
      refine Fin.cases ?_ (fun i=>?_) i
      · simp [profile]
      · simpa [profile] using ih i

theorem padded_profile_sq (n:ℕ)(j:Fin 12):SquareWave (paddedPacket n j):=
  chirp_squareWave _ (profile_pos n j)
theorem moved_sq (n:ℕ)(R:ℝ)(j:Fin 12):SquareWave (movedPacket n R j):=
  translate_squareWave _ (padded_profile_sq n j) _
theorem sum_sq (n:ℕ)(R:ℝ):SquareWave (sumPacket n R):=
  squareWave_sum _ (moved_sq n R)

theorem padded_crossNorm (n:ℕ)(i j:Fin 12):
    crossNorm (paddedPacket n i) (paddedPacket n j)=Cpacket (angle j-angle i)^3:=by
  unfold paddedPacket
  rw [tensor_chirp_cross_norm]
  induction n with
  | zero=>simp [profile,packet_one_cross,Finset.prod_const]
  | succ n ih=>
    rw [Fin.prod_univ_succ]
    simp only [profile,Fin.cons_zero,Fin.cons_succ,vacuum_cross,one_mul]
    exact ih

theorem padded_cohNorm_sq (n:ℕ)(j:Fin 12):
    coherentNorm (paddedPacket n j)^2=(4:ℝ)^n*(4*Ls)^3:=by
  unfold paddedPacket
  rw [tensor_chirp_N,←Finset.prod_pow]
  induction n with
  | zero=>simp [profile,packet_oneN_sq,Finset.prod_const]
  | succ n ih=>
    rw [Fin.prod_univ_succ]
    simp only [profile,Fin.cons_zero,Fin.cons_succ,vacuum_oneN_sq]
    rw [ih,pow_succ]
    ring

theorem padded_cross_cont (n:ℕ)(i j:Fin 12):
    Continuous (fun r=>crossWigner (paddedPacket n i) (paddedPacket n j) r):=
  tensor_chirp_cross_continuous _ _ (profile_pos n i) (profile_pos n j)

theorem padded_cross_abs_int (n:ℕ)(i j:Fin 12):
    Integrable (fun r=>‖crossWigner (paddedPacket n i) (paddedPacket n j) r‖):=
  tensor_chirp_cross_integrable _ _ (profile_pos n i) (profile_pos n j)

theorem padded_cross_int (n:ℕ)(i j:Fin 12):
    Integrable (fun r=>crossWigner (paddedPacket n i) (paddedPacket n j) r):=by
  apply (padded_cross_abs_int n i j).mono' (padded_cross_cont n i j).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun _=>le_rfl

theorem padded_amp_int (n:ℕ)(j:Fin 12):
    Integrable (fun r=>‖coherentAmp (paddedPacket n j) r‖):=
  tensor_chirp_amp_integrable _ (profile_pos n j)

theorem moved_amp_int (n:ℕ)(R:ℝ)(j:Fin 12):
    Integrable (fun r=>‖coherentAmp (movedPacket n R j) r‖):=by
  unfold movedPacket
  simp_rw [amp_translate_abs,sub_eq_add_neg]
  exact (padded_amp_int n j).comp_add_right _

theorem moved_cross_abs_int (n:ℕ)(R:ℝ)(i j:Fin 12):
    Integrable (fun r=>‖crossWigner (movedPacket n R i) (movedPacket n R j) r‖):=by
  unfold movedPacket
  simp_rw [cross_translate_abs,sub_eq_add_neg]
  exact (padded_cross_abs_int n i j).comp_add_right _

theorem moved_cross_cont (n:ℕ)(R:ℝ)(i j:Fin 12):
    Continuous (fun r=>crossWigner (movedPacket n R i) (movedPacket n R j) r):=by
  unfold movedPacket
  simp_rw [cross_translate]
  apply Continuous.mul
  · unfold oscillation realDot momentum; fun_prop
  · exact (padded_cross_cont n i j).comp (continuous_id.sub continuous_const)

theorem moved_cross_int (n:ℕ)(R:ℝ)(i j:Fin 12):
    Integrable (fun r=>crossWigner (movedPacket n R i) (movedPacket n R j) r):=by
  apply (moved_cross_abs_int n R i j).mono' (moved_cross_cont n R i j).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun _=>le_rfl

theorem sum_amp_int (n:ℕ)(R:ℝ):
    Integrable (fun r=>‖coherentAmp (sumPacket n R) r‖):=by
  unfold sumPacket
  simp_rw [amp_sum _ (moved_sq n R)]
  have hmeas (j:Fin 12):Continuous (fun r=>coherentAmp (movedPacket n R j) r):=by
    unfold movedPacket paddedPacket
    simp_rw [amp_translate,tensor_chirp_amp]
    refine Continuous.mul ?_ ?_
    · unfold oscillation realDot momentum; fun_prop
    · apply continuous_finsetProd _
      intro i hi
      exact (oneAmp_continuous _ (profile_pos n j i)).comp
        ((continuous_apply i).comp (continuous_id.sub continuous_const))
  apply (integrable_finsetSum _ (fun j hj=>moved_amp_int n R j)).mono'
    (continuous_finsetSum _ (fun j hj=>hmeas j)).norm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun r=>by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_sum_le _ _

theorem sum_cross_int (n:ℕ)(R:ℝ):
    Integrable (fun r=>crossWigner (sumPacket n R) (sumPacket n R) r):=by
  unfold sumPacket
  simp_rw [cross_sum _ (moved_sq n R)]
  exact integrable_finsetSum _ (fun i hi=>integrable_finsetSum _ (fun j hj=>moved_cross_int n R i j))

theorem sum_finite (n:ℕ)(R:ℝ):FiniteObservation (sumPacket n R):=
  ⟨sum_amp_int n R,(sum_cross_int n R).norm⟩

theorem coherentNorm_nonneg {m:ℕ}(f:Wave m):0≤coherentNorm f:=by
  unfold coherentNorm; exact mul_nonneg (by positivity) (integral_nonneg fun _=>norm_nonneg _)

theorem sum_coh_upper (n:ℕ)(R:ℝ):
    (4:ℝ)⁻¹^(n+3)*coherentNorm (sumPacket n R)^2≤144*Ls^3:=by
  let N:=coherentNorm (paddedPacket n (0:Fin 12))
  have hN:0≤N:=coherentNorm_nonneg _
  have hconst (j:Fin 12):coherentNorm (movedPacket n R j)=N:=by
    unfold movedPacket
    rw [translate_coherentNorm]
    apply (pow_left_inj₀ (coherentNorm_nonneg _) hN (by decide:2≠0)).mp
    rw [padded_cohNorm_sq]
    exact (padded_cohNorm_sq n 0).symm
  have hI : (∫ r,‖coherentAmp (sumPacket n R) r‖)≤
      ∫ r,∑j:Fin 12,‖coherentAmp (movedPacket n R j) r‖:=by
    apply integral_mono (sum_amp_int n R)
      (integrable_finsetSum univ (fun j hj=>moved_amp_int n R j))
    intro r
    unfold sumPacket
    change ‖coherentAmp (fun y=>∑ j:Fin 12,movedPacket n R j y) r‖≤∑ j:Fin 12,‖coherentAmp (movedPacket n R j) r‖
    rw [amp_sum _ (moved_sq n R)]
    exact norm_sum_le _ _
  have htri : coherentNorm (sumPacket n R)≤12*N:=by
    calc
      _≤((2*Real.pi)^(n+3))⁻¹*(∫ r,∑j:Fin 12,‖coherentAmp (movedPacket n R j) r‖):=
        mul_le_mul_of_nonneg_left hI (by positivity)
      _=∑j:Fin 12,coherentNorm (movedPacket n R j):=by
        rw [integral_finsetSum univ (fun j hj=>moved_amp_int n R j),Finset.mul_sum]
        rfl
      _=12*N:=by simp [hconst,Finset.sum_const]
  have hsq:=pow_le_pow_left₀ (coherentNorm_nonneg _) htri 2
  calc
    _≤(4:ℝ)⁻¹^(n+3)*(12*N)^2:=mul_le_mul_of_nonneg_left hsq (by positivity)
    _=_:=by
      rw [mul_pow,show N^2=(4:ℝ)^n*(4*Ls)^3 from padded_cohNorm_sq n 0]
      rw [pow_add,mul_pow]
      have hh:(4:ℝ)⁻¹^n*(4:ℝ)^n=1:=by rw [←mul_pow]; norm_num
      calc
        _=(4:ℝ)⁻¹^n*(4:ℝ)^n*((4:ℝ)⁻¹^3*12^2*4^3)*Ls^3:=by ring
        _=_:=by rw [hh]; norm_num

end
end F19
