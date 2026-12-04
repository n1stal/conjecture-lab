module
public import BaxterRepeatPacket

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

def scaledBank (r:ℕ)(M:ℝ):Laurent:=scalar (packetAmp r M:ℂ)*bankPoly r

lemma scaledBank_norm (r:ℕ)(M:ℝ)(hM:0≤M):
    Wnorm (scaledBank r M)≤packetAmp r M*(period r:ℝ) := by
  have h:=Wnorm_scalar_mul_le (packetAmp r M:ℂ) (bankPoly r)
  unfold scaledBank
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (packetAmp_nonneg r M hM)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by rw [←bank_actual];exact bank_lin_norm _ _ _) (packetAmp_nonneg r M hM))

lemma scaledBank_reflect (r:ℕ)(M:ℝ):
    reflect (scaledBank r M)=shift (-((period r:ℤ)-1)) (scaledBank r M) := by
  unfold scaledBank
  rw [reflect_mul,reflect_scalar,show star (packetAmp r M:ℂ)=(packetAmp r M:ℂ) by simp,bank_reflect]
  unfold shift
  ring

lemma packetLin_repeat (r:ℕ)(M:ℝ):
    packetLinear r M=∑ j ∈ Finset.range (period r),shift ((j*period r:ℕ):ℤ) (scaledBank r M) := by
  unfold packetLinear packetF packetLen
  rw [polyPart_scale,pow_two,bank_poly_repeat,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  unfold shift scaledBank
  ring

/-- True linear packet is palindromic about its interval midpoint. -/
theorem packetLin_reflect (r:ℕ)(M:ℝ):
    reflect (packetLinear r M)=shift (-((packetLen r:ℤ)-1)) (packetLinear r M) := by
  let p:=period r
  let B:=scaledBank r M
  have hp:0<p:=period_pos r
  rw [packetLin_repeat,reflect_sum,shift_sum]
  calc
    _ = ∑ j ∈ Finset.range p,shift (-((j*p:ℕ):ℤ)-((p:ℤ)-1)) B := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [reflect_shift,scaledBank_reflect,shift_add]
      congr 2
    _ = ∑ j ∈ Finset.range p,shift (-((packetLen r:ℤ)-1)+(((p-1-j)*p:ℕ):ℤ)) B := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj':j<p:=Finset.mem_range.mp hj
      congr 2
      have h1:1≤p:=by omega
      have h2:j≤p-1:=by omega
      unfold packetLen
      push_cast [Nat.cast_sub h2,Nat.cast_sub h1]
      change -((j:ℤ)*(p:ℤ))-((p:ℤ)-1)= -((p:ℤ)^2-1)+((p:ℤ)-1-(j:ℤ))*(p:ℤ)
      ring
    _ = _ := by
      calc
        _ = ∑ j ∈ Finset.range p,shift (-((packetLen r:ℤ)-1)+((j*p:ℕ):ℤ)) B :=
          Finset.sum_range_reflect (fun j=>shift (-((packetLen r:ℤ)-1)+((j*p:ℕ):ℤ)) B) p
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [shift_add]

lemma packetLin_period_diff (r:ℕ)(M:ℝ):
    shift (period r:ℤ) (packetLinear r M)-packetLinear r M=
      shift (packetLen r:ℤ) (scaledBank r M)-scaledBank r M := by
  let p:=period r
  let B:=scaledBank r M
  let f:ℕ→Laurent:=fun j=>shift ((j*p:ℕ):ℤ) B
  have hshift:shift (p:ℤ) (packetLinear r M)=∑ j ∈ Finset.range p,f (j+1) := by
    rw [packetLin_repeat,shift_sum]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [f]
    rw [shift_add]
    push_cast
    change shift ((p:ℤ)+(j:ℤ)*(p:ℤ)) B=shift (((j:ℤ)+1)*(p:ℤ)) B
    congr 2
    ring
  have hsum:(∑ j ∈ Finset.range p,f (j+1))+f 0=(∑ j ∈ Finset.range p,f j)+f p:=by
    rw [←Finset.sum_range_succ',Finset.sum_range_succ]
  rw [hshift,packetLin_repeat]
  have hh:(∑ j ∈ Finset.range p,f (j+1))-(∑ j ∈ Finset.range p,f j)=f p-f 0 := by
    calc
      _ = ((∑ j ∈ Finset.range p,f (j+1))+f 0)-((∑ j ∈ Finset.range p,f j)+f 0):=by ring
      _ = _ := by rw [hsum];ring
  change (∑ j ∈ Finset.range p,f (j+1))-(∑ j ∈ Finset.range p,f j)=_
  rw [hh]
  simp [f,B,p,packetLen,pow_two]

lemma repeated_shift_nat_bound (P:Laurent)(p:ℤ)(K:ℝ)(hK:0≤K)
    (h:Wnorm (shift p P-P)≤K)(n:ℕ):
    Wnorm (shift ((n:ℤ)*p) P-P)≤(n:ℝ)*K := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he:shift (((n+1:ℕ):ℤ)*p) P-P=
        shift p (shift ((n:ℤ)*p) P-P)+(shift p P-P) := by
      rw [shift_sub_poly,shift_add]
      push_cast
      rw [show ((n:ℤ)+1)*p=p+(n:ℤ)*p by ring]
      ring
    rw [he]
    refine (Wnorm_add _ _).trans ?_
    rw [Wnorm_shift]
    refine (add_le_add ih h).trans_eq ?_
    push_cast
    ring

lemma opposite_shift_norm (P:Laurent)(t:ℤ):
    Wnorm (shift (-t) P-P)=Wnorm (shift t P-P) := by
  rw [←Wnorm_shift t (shift (-t) P-P),shift_sub_poly,shift_add,add_neg_cancel,shift_zero,
    show P-shift t P= -(shift t P-P) by ring,Wnorm_neg]

theorem repeated_shift_bound (P:Laurent)(p:ℤ)(K:ℝ)(hK:0≤K)
    (h:Wnorm (shift p P-P)≤K)(n:ℤ):
    Wnorm (shift (n*p) P-P)≤(n.natAbs:ℝ)*K := by
  by_cases hn:0≤n
  · have he:(n.natAbs:ℤ)=n:=by omega
    simpa only [he] using repeated_shift_nat_bound P p K hK h n.natAbs
  · have he:n= -(n.natAbs:ℤ):=by omega
    have he':n*p= -((n.natAbs:ℤ)*p):=by rw [←neg_mul,←he]
    rw [he',opposite_shift_norm]
    exact repeated_shift_nat_bound P p K hK h n.natAbs

theorem packetLin_shift_bound (r:ℕ)(M:ℝ)(hM:0≤M)(j:ℤ):
    Wnorm (shift (j*(period r:ℤ)) (packetLinear r M)-packetLinear r M)≤
      (j.natAbs:ℝ)*(2*packetAmp r M*(period r:ℝ)) := by
  apply repeated_shift_bound _ _ _ (by have :=packetAmp_nonneg r M hM;positivity)
  rw [packetLin_period_diff]
  refine (Wnorm_sub _ _).trans ?_
  rw [Wnorm_shift]
  linarith [scaledBank_norm r M hM]

lemma shifted_palindrome (P:Laurent)(D t:ℤ)(h:reflect P=shift t P):
    reflect (shift D P)=shift (t-2*D) (shift D P) := by
  rw [reflect_shift,h,shift_add,shift_add]
  congr 1
  ring

lemma shifted_difference_norm (P:Laurent)(s t:ℤ):
    Wnorm (shift s (shift t P)-shift t P)=Wnorm (shift s P-P) := by
  rw [shift_add,add_comm s t,←shift_add,←shift_sub_poly,Wnorm_shift]

/-- On a palindromic linear packet, the non-conjugated square and the
absolute square have exactly the same coefficient norm. -/
theorem palindrome_square_norm (P:Laurent)(t:ℤ)(h:reflect P=shift t P):
    Wnorm (P*P)=Wnorm (P*reflect P) := by
  rw [h]
  have he:P*shift t P=shift t (P*P):=by unfold shift;ring
  rw [he,Wnorm_shift]

#print axioms packetLin_reflect
#print axioms packetLin_period_diff
#print axioms packetLin_shift_bound
#print axioms palindrome_square_norm
end BaxterNLFT
end
