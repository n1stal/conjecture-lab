module
public import BaxterTruncCircle
public import BaxterBankPoly

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

def bankSizeParam (n k:ℕ):ℕ:=n^(4*(k+1))
def bankProjParam (n E:ℕ):ℝ:=((E:ℝ)+4)*(n:ℝ)
def bankDeltaParam (n k:ℕ)(B:ℝ):ℝ:=2*B/(n:ℝ)^(2*k+1)
def bankUParam (n k:ℕ)(B:ℝ):ℝ:=(bankDeltaParam n k B)^2

lemma real_pow_ge_base (N:ℝ)(hN:1≤N)(p:ℕ)(hp:0<p):N≤N^p := by
  cases p with
  | zero => omega
  | succ p =>
    rw [pow_succ']
    exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ hN)

lemma bankU_eq (n k:ℕ)(B:ℝ):
    bankUParam n k B=(4*B^2)/(n:ℝ)^(4*k+2) := by
  unfold bankUParam bankDeltaParam
  rw [div_pow,←pow_mul,show (2*k+1)*2=4*k+2 by omega]
  ring

lemma bankProj_sq_u (n k E:ℕ)(B:ℝ)(hn:0<n):
    (bankProjParam n E)^2*bankUParam n k B=
      (((E:ℝ)+4)^2*(4*B^2))/(n:ℝ)^(4*k) := by
  have hn0:(n:ℝ)≠0:=by exact_mod_cast hn.ne'
  unfold bankProjParam
  rw [bankU_eq,pow_add (n:ℝ) (4*k) 2]
  field_simp [hn0,pow_ne_zero _ hn0]
  <;> ring

lemma bankProj_u (n k E:ℕ)(B:ℝ)(hn:0<n):
    bankProjParam n E*bankUParam n k B=
      (((E:ℝ)+4)*(4*B^2))/(n:ℝ)^(4*k+1) := by
  have hn0:(n:ℝ)≠0:=by exact_mod_cast hn.ne'
  unfold bankProjParam
  rw [bankU_eq,show 4*k+2=(4*k+1)+1 by omega,pow_succ (n:ℝ) (4*k+1)]
  field_simp [hn0,pow_ne_zero _ hn0]
  <;> ring

lemma residual_rate_algebra (C u m:ℝ)(k:ℕ)(hk:0<k):
    m^k*(2*C*(k:ℝ)^2*(C*u)^2*(homRatio k C u)^(k-1))=
      2*(k:ℝ)^(k+1)*C^(2*k+1)*u^(k+1)*m^k := by
  unfold homRatio
  rw [mul_pow ((k:ℝ)*C^2) u,mul_pow (k:ℝ) (C^2),←pow_mul]
  calc
    _ = 2*((k:ℝ)^2*(k:ℝ)^(k-1))*(C^3*C^(2*(k-1)))*(u^2*u^(k-1))*m^k:=by ring
    _ = _:=by rw [←pow_add,←pow_add,←pow_add,
      show 2+(k-1)=k+1 by omega,show 3+2*(k-1)=2*k+1 by omega]

/-- The exact negative net exponent is one, after multiplying the
circle residual by the square root of the top-band cardinality. -/
lemma bank_residual_rate (n k E:ℕ)(B:ℝ)(hn:0<n)(hk:0<k):
    (bankSizeParam n k:ℝ)^k*
      (2*bankProjParam n E*(k:ℝ)^2*(bankProjParam n E*bankUParam n k B)^2*
        (homRatio k (bankProjParam n E) (bankUParam n k B))^(k-1))=
      2*(k:ℝ)^(k+1)*((E:ℝ)+4)^(2*k+1)*(4*B^2)^(k+1)/(n:ℝ) := by
  rw [residual_rate_algebra _ _ _ k hk,bankU_eq]
  have hn0:(n:ℝ)≠0:=by exact_mod_cast hn.ne'
  unfold bankSizeParam bankProjParam
  push_cast
  have hu:((4*B^2)/(n:ℝ)^(4*k+2))^(k+1)=
      (4*B^2)^(k+1)/(n:ℝ)^((4*k+2)*(k+1)) := by rw [div_pow,←pow_mul]
  have hm:((n:ℝ)^(4*(k+1)))^k=(n:ℝ)^(4*(k+1)*k):=(pow_mul _ _ _).symm
  rw [mul_pow ((E:ℝ)+4) (n:ℝ),hu,hm]
  have he:(4*k+2)*(k+1)=(2*k+1)+4*(k+1)*k+1:=by ring
  rw [he,pow_succ (n:ℝ) ((2*k+1)+4*(k+1)*k),pow_add (n:ℝ) (2*k+1) (4*(k+1)*k)]
  field_simp [hn0,pow_ne_zero _ hn0]
  <;> ring

/-- One exact Archimedean choice of n meets simultaneously every
contraction, collision and pure-band analytic error allowance.
The extra eta controls both the original uniform b norm and the
distance of a from one, as tightly as needed. -/
theorem choose_bank_parameters (k:ℕ)(hk:0<k)(B:ℝ)(hB:1<B)(E N0:ℕ)
    (η:ℝ)(hη:0<η):
    ∃ n:ℕ,N0≤n ∧ 3≤n ∧
      let m:=bankSizeParam n k
      let C:=bankProjParam n E
      let δ:=bankDeltaParam n k B
      let u:=bankUParam n k B
      let q:=homRatio k C u
      (8*C^2*u≤1) ∧ q≤1/2 ∧ 2*C*u<1/2 ∧
      (homogeneousCount k:ℝ)*(k:ℝ)^2*B^(2*k)/(m:ℝ)≤1 ∧
      (m:ℝ)^k*(2*C*(k:ℝ)^2*(C*u)^2*q^(k-1))≤1 ∧
      δ<η ∧ 2*C*u<η := by
  have hB0:0<B:=by linarith
  let A:ℝ:=(E:ℝ)+4
  let U:ℝ:=4*B^2
  let K1:ℝ:=8*A^2*U
  let K2:ℝ:=2*(k:ℝ)*A^2*U
  let K3:ℝ:=4*A*U
  let K4:ℝ:=(homogeneousCount k:ℝ)*(k:ℝ)^2*B^(2*k)
  let K5:ℝ:=2*(k:ℝ)^(k+1)*A^(2*k+1)*U^(k+1)
  let K6:ℝ:=2*B/η
  let K7:ℝ:=2*A*U/η
  have h1:0≤K1:=by unfold K1 A U;positivity
  have h2:0≤K2:=by unfold K2 A U;positivity
  have h3:0≤K3:=by unfold K3 A U;positivity
  have h4:0≤K4:=by unfold K4;positivity
  have h5:0≤K5:=by unfold K5 A U;positivity
  have h6:0≤K6:=by unfold K6;positivity
  have h7:0≤K7:=by unfold K7 A U;positivity
  obtain ⟨n,hn⟩:=exists_nat_gt ((N0:ℝ)+3+K1+K2+K3+K4+K5+K6+K7)
  have hnN0:(N0:ℝ)<n:=by linarith
  have hn3:3<(n:ℝ):=by linarith
  have hnN:0<n:=by exact_mod_cast (show 0<(n:ℝ) by linarith)
  have hnR:1≤(n:ℝ):=by linarith
  have hn0:0<(n:ℝ):=by linarith
  have hk1:K1<(n:ℝ):=by linarith
  have hk2:K2<(n:ℝ):=by linarith
  have hk3:K3<(n:ℝ):=by linarith
  have hk4:K4<(n:ℝ):=by linarith
  have hk5:K5<(n:ℝ):=by linarith
  have hk6:K6<(n:ℝ):=by linarith
  have hk7:K7<(n:ℝ):=by linarith
  refine ⟨n,by exact_mod_cast hnN0.le,by exact_mod_cast hn3.le,?_⟩
  dsimp only
  have he1:=bankProj_sq_u n k E B hnN
  change (bankProjParam n E)^2*bankUParam n k B=A^2*U/(n:ℝ)^(4*k) at he1
  have he2:=bankProj_u n k E B hnN
  change bankProjParam n E*bankUParam n k B=A*U/(n:ℝ)^(4*k+1) at he2
  have hp1:=real_pow_ge_base (n:ℝ) hnR (4*k) (by omega)
  have hp2:=real_pow_ge_base (n:ℝ) hnR (4*k+1) (by omega)
  have hp3:=real_pow_ge_base (n:ℝ) hnR (2*k+1) (by omega)
  have hp4:=real_pow_ge_base (n:ℝ) hnR (4*(k+1)) (by omega)
  have hb1:8*(bankProjParam n E)^2*bankUParam n k B≤1 := by
    rw [mul_assoc,he1,←mul_div_assoc]
    apply (div_le_one₀ (pow_pos hn0 _)).mpr
    simpa [K1,mul_assoc] using hk1.le.trans hp1
  have hb2:homRatio k (bankProjParam n E) (bankUParam n k B)≤1/2 := by
    unfold homRatio
    rw [mul_assoc,he1,←mul_div_assoc]
    apply (div_le_iff₀ (pow_pos hn0 _)).mpr
    change (k:ℝ)*(A^2*U)≤1/2*(n:ℝ)^(4*k)
    have h:K2≤(n:ℝ)^(4*k):=hk2.le.trans hp1
    unfold K2 at h
    linarith
  have hb3:2*bankProjParam n E*bankUParam n k B<1/2 := by
    rw [mul_assoc,he2,←mul_div_assoc]
    apply (div_lt_iff₀ (pow_pos hn0 _)).mpr
    have h:K3<(n:ℝ)^(4*k+1):=hk3.trans_le hp2
    unfold K3 at h
    linarith
  have hb4:(homogeneousCount k:ℝ)*(k:ℝ)^2*B^(2*k)/(bankSizeParam n k:ℝ)≤1 := by
    unfold bankSizeParam
    push_cast
    exact (div_le_one₀ (pow_pos hn0 _)).mpr (hk4.le.trans hp4)
  have hb5:(bankSizeParam n k:ℝ)^k*
        (2*bankProjParam n E*(k:ℝ)^2*(bankProjParam n E*bankUParam n k B)^2*
          (homRatio k (bankProjParam n E) (bankUParam n k B))^(k-1))≤1 := by
    rw [bank_residual_rate n k E B hnN hk]
    exact (div_le_one₀ hn0).mpr hk5.le
  have hb6:bankDeltaParam n k B<η := by
    unfold bankDeltaParam
    apply (div_lt_iff₀ (pow_pos hn0 _)).mpr
    have h:2*B<(n:ℝ)*η:=(div_lt_iff₀ hη).mp hk6
    exact (h.trans_le (mul_le_mul_of_nonneg_right hp3 hη.le)).trans_eq (mul_comm _ _)
  have hb7:2*bankProjParam n E*bankUParam n k B<η := by
    rw [mul_assoc,he2,←mul_div_assoc]
    apply (div_lt_iff₀ (pow_pos hn0 _)).mpr
    have h:2*A*U<(n:ℝ)*η:=(div_lt_iff₀ hη).mp hk7
    have hh:=h.trans_le (mul_le_mul_of_nonneg_right hp2 hη.le)
    rw [mul_comm ((n:ℝ)^(4*k+1)) η] at hh
    simpa [mul_assoc] using hh
  exact ⟨hb1,hb2,hb3,hb4,hb5,hb6,hb7⟩

#print axioms bank_residual_rate
#print axioms choose_bank_parameters
end BaxterNLFT
end
