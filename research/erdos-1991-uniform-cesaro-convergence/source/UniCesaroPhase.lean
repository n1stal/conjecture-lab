module
public import UniCesaroPhaseCells

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.Uniform
open Finset Set Real
open scoped BigOperators Classical
set_option maxHeartbeats 500000

def sampledPhaseWeight {M N:ℕ}(θ A:ℝ)(b:ℤ)(i:Fin (2*M)):ℝ:=
  phaseCap N (A+(b:ℝ)*wrapAngle (θ-circleAngle i))/
    |wrapAngle (θ-circleAngle i)|

theorem sampled_phase_annuli {M N:ℕ}(hN:2≤N)(hM:N≤M)
    (θ A:ℝ){b:ℤ}(hb:b≠0)(J:ℕ)
    (S:Finset (Fin (2*M)))
    (hx:∀i∈S,1/(N:ℝ)< |wrapAngle (θ-circleAngle i)| ∧
      |wrapAngle (θ-circleAngle i)|≤(4:ℝ)^J/(N:ℝ)):
    (Real.pi/(M:ℝ))*(∑i∈S,sampledPhaseWeight (N:=N) θ A b i)≤
      200*∑j∈range J,((1/2:ℝ)^j+|(b:ℝ)| * (2:ℝ)^j/(N:ℝ)):=by
  classical
  induction J generalizing S with
  | zero =>
    have h:S=∅:=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have he:=hx i hi
      simp only [pow_zero] at he
      linarith
    simp [h]
  | succ J ih =>
    let X:=S.filter (fun i=>|wrapAngle (θ-circleAngle i)|≤(4:ℝ)^J/(N:ℝ))
    let Y:=S.filter (fun i=>¬ |wrapAngle (θ-circleAngle i)|≤(4:ℝ)^J/(N:ℝ))
    have hX:=ih X (fun i hi=>⟨(hx i (Finset.mem_filter.mp hi).1).1,
      (Finset.mem_filter.mp hi).2⟩)
    have hY:=sampled_phase_annulus hN hM θ A hb J Y (fun i hi=>by
      constructor
      · exact le_of_not_ge (Finset.mem_filter.mp hi).2
      · exact ((hx i (Finset.mem_filter.mp hi).1).2).trans_eq (by rw [pow_succ];ring))
    have he:(∑i∈S,sampledPhaseWeight (N:=N) θ A b i)=
        (∑i∈X,sampledPhaseWeight (N:=N) θ A b i)+
        (∑i∈Y,sampledPhaseWeight (N:=N) θ A b i):=by
      symm
      exact Finset.sum_filter_add_sum_filter_not S _ _
    rw [he,mul_add,Finset.sum_range_succ,mul_add]
    exact add_le_add hX hY

/-- The actual uniformly sampled phase estimate, for ANY real target angle
and phase offset and every nonzero integer slope. The proof is finite and
covers arbitrarily close resonances. -/
theorem sampled_phase_bound {M N:ℕ}(hN:2≤N)(hM:N≤M)
    (θ A:ℝ){b:ℤ}(hb:b≠0):
    (Real.pi/(M:ℝ))*(∑i∈(univ:Finset (Fin (2*M))).filter
      (fun i=>1/(N:ℝ)< |wrapAngle (θ-circleAngle i)|),
      sampledPhaseWeight (N:=N) θ A b i)≤1200*(1+|(b:ℝ)|):=by
  classical
  have hN0:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have hN1:1≤(N:ℝ):=by exact_mod_cast (show 1≤N by omega)
  have hex:∃J:ℕ,4*N≤4^J:=by
    refine ⟨4*N,?_⟩
    have h:= (Nat.lt_two_pow_self (n:=4*N)).le
    exact h.trans (Nat.pow_le_pow_left (by decide:2≤4) _)
  let J:=Nat.find hex
  have hJ:4*N≤4^J:=Nat.find_spec hex
  have hJpos:0<J:=by
    by_contra h
    have he:J=0:=by omega
    rw [he,pow_zero] at hJ
    omega
  have hJcap:4^J≤16*N:=by
    have hprev:¬4*N≤4^(J-1):=Nat.find_min hex (by omega)
    have hlt:4^(J-1)<4*N:=lt_of_not_ge hprev
    have hrel:4^J=4^(J-1)*4:=by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
    rw [hrel]
    omega
  have hJreal:4*(N:ℝ)≤(4:ℝ)^J:=by exact_mod_cast hJ
  have hJcap':(4:ℝ)^J≤16*(N:ℝ):=by exact_mod_cast hJcap
  have h2J:(2:ℝ)^J≤4*(N:ℝ):=by
    have he:((2:ℝ)^J)^2=(4:ℝ)^J:=by rw [←pow_mul,mul_comm J,pow_mul];norm_num
    have hs:=hJcap'
    rw [←he] at hs
    have hsq:16*(N:ℝ)≤(4*(N:ℝ))^2:=by nlinarith
    exact le_of_pow_le_pow_left₀ (show (2:ℕ)≠0 by decide) (by positivity) (hs.trans hsq)
  let S:Finset (Fin (2*M)):=(univ:Finset (Fin (2*M))).filter
    (fun i=>1/(N:ℝ)< |wrapAngle (θ-circleAngle i)|)
  have hx:∀i∈S,1/(N:ℝ)< |wrapAngle (θ-circleAngle i)| ∧
      |wrapAngle (θ-circleAngle i)|≤(4:ℝ)^J/(N:ℝ):=by
    intro i hi
    refine ⟨(Finset.mem_filter.mp hi).2,?_⟩
    have h:=phaseDist_le_pi (θ-circleAngle i)
    refine h.trans (Real.pi_lt_four.le.trans ?_)
    exact (le_div_iff₀ hN0).mpr hJreal
  have h:=sampled_phase_annuli hN hM θ A hb J S hx
  have hg:(∑j∈range J,(2:ℝ)^j)≤(2:ℝ)^J:=by
    rw [geom_sum_eq (show (2:ℝ)≠1 by norm_num)]
    ring_nf
    linarith
  rw [Finset.sum_add_distrib] at h
  have hs:(∑j∈range J,|(b:ℝ)| * (2:ℝ)^j/(N:ℝ))≤4* |(b:ℝ)|:=by
    have he:(∑j∈range J,|(b:ℝ)| * (2:ℝ)^j/(N:ℝ))=
        |(b:ℝ)| * (∑j∈range J,(2:ℝ)^j)/(N:ℝ):=by
      rw [div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      rw [div_eq_mul_inv]
    rw [he]
    apply (div_le_iff₀ hN0).mpr
    have hm:=mul_le_mul_of_nonneg_left (hg.trans h2J) (abs_nonneg (b:ℝ))
    linarith
  have h0:=capGeom_half J
  exact h.trans (by linarith [abs_nonneg (b:ℝ)])

theorem sampled_near_count {M N:ℕ}(hN:2≤N)(hM:N≤M)(θ:ℝ):
    (Real.pi/(M:ℝ))*(N:ℝ)*(((univ:Finset (Fin (2*M))).filter
      (fun i=>|wrapAngle (θ-circleAngle i)|≤1/(N:ℝ))).card:ℝ)≤10:=by
  let h:ℝ:=Real.pi/(M:ℝ)
  let S:Finset (Fin (2*M)):=(univ:Finset (Fin (2*M))).filter
      (fun i=>|wrapAngle (θ-circleAngle i)|≤1/(N:ℝ))
  have hN0:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have hM0:0<(M:ℝ):=by exact_mod_cast (show 0<M by omega)
  have hh:0<h:=by positivity
  have hc:=separated_card_ball S (fun i=>wrapAngle (θ-circleAngle i))
    hh (c:=0) (r:=1/(N:ℝ)) (by positivity)
    (circleGrid_spacing (by omega) θ S) (fun i hi=>by
      simpa using (Finset.mem_filter.mp hi).2)
  have hm: h*(N:ℝ)*(S.card:ℝ)≤h*(N:ℝ)*(2*(1/(N:ℝ))/h+2):=
    mul_le_mul_of_nonneg_left hc (by positivity)
  have hHN:h*(N:ℝ)≤4:=by
    dsimp [h]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hM0).mpr
    have hMN:(N:ℝ)≤M:=by exact_mod_cast hM
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le hN0.le]
  have he:h*(N:ℝ)*(2*(1/(N:ℝ))/h+2)=2+2*(h*(N:ℝ)):=by
    field_simp [hN0.ne',hh.ne'] <;> ring
  rw [he] at hm
  exact hm.trans (by linarith)

theorem sampled_far_square {M N:ℕ}(hN:2≤N)(hM:N≤M)(θ:ℝ):
    (Real.pi/(M:ℝ))*(∑i∈(univ:Finset (Fin (2*M))).filter
      (fun i=>1/(N:ℝ)< |wrapAngle (θ-circleAngle i)|),
      1/((N:ℝ)* |wrapAngle (θ-circleAngle i)|^2))≤34:=by
  let h:ℝ:=Real.pi/(M:ℝ)
  let S:Finset (Fin (2*M)):=(univ:Finset (Fin (2*M))).filter
      (fun i=>1/(N:ℝ)< |wrapAngle (θ-circleAngle i)|)
  let x:Fin (2*M)→ℝ:=fun i=>wrapAngle (θ-circleAngle i)
  have hN0:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have hM0:0<(M:ℝ):=by exact_mod_cast (show 0<M by omega)
  have hh:0<h:=by positivity
  have hc:=separated_cap_square S x hh (δ:=1/(N:ℝ)) (by positivity)
    (circleGrid_spacing (by omega) θ S) (c:=0)
  have he:(∑i∈S,1/((N:ℝ)* |x i|^2))=
      (N:ℝ)*(∑i∈S,distCap (1/(N:ℝ)) |x i-0|^2):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hlt:1/(N:ℝ)< |x i|:=(Finset.mem_filter.mp hi).2
    have hpos:0< |x i|:=lt_trans (by positivity) hlt
    rw [sub_zero,distCap,if_neg (not_le_of_gt hlt)]
    field_simp [hN0.ne',hpos.ne'] <;> ring
  change h*(∑i∈S,1/((N:ℝ)* |x i|^2))≤_
  rw [he,←mul_assoc]
  have hm:=mul_le_mul_of_nonneg_left hc (show 0≤h*(N:ℝ) by positivity)
  have hHN:h*(N:ℝ)≤4:=by
    dsimp [h]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hM0).mpr
    have hMN:(N:ℝ)≤M:=by exact_mod_cast hM
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le hN0.le]
  have he':h*(N:ℝ)*(10*(1/(N:ℝ))/h+6)=10+6*(h*(N:ℝ)):=by
    field_simp [hN0.ne',hh.ne'] <;> ring
  rw [he'] at hm
  exact hm.trans (by linarith)

#print axioms sampled_phase_bound
#print axioms sampled_near_count
#print axioms sampled_far_square
end Erdos1991Cesaro.Uniform
