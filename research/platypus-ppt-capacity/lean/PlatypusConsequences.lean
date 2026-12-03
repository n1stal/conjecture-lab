module
public import PlatypusProtocol
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Floor.Semiring
@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder
namespace PlatypusPPT
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1800000
variable {A B:Type}[Fintype A][DecidableEq A][Fintype B][DecidableEq B]

theorem multiTest_trace_pair{m r K:ℕ}(hm:0<m):
    (multiTest m r K*powBip (omegaState m) r).trace=(fidelityOpt m r K:ℂ):=by
  unfold multiTest
  rw[Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,powBip_trace_pair,witness_trace_pair hm,one_pow,mul_one]

theorem distill_exact_state{K:ℕ}(hK:1<K)(Q X:Op (A×B))(hX:density X)(hQ:(Q*X).trace=1):
    distill K Q X=phi K:=by
  change (Q*X).trace • phi K+((1-Q)*X).trace • orthState K=phi K
  rw[hQ,Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,hX.2,hQ,sub_self,one_smul,zero_smul,add_zero]

theorem eraseOne_exact_state(X:Op (A×B))(hX:density X):eraseOne X=phi 1:=by
  change (1*X).trace • phi 1=phi 1
  rw[Matrix.one_mul,hX.2,one_smul]

theorem phi_self_pair{K:ℕ}(hK:0<K):pairing (phi K) (phi K)=1:=by
  unfold pairing
  rw[phi_idem hK,(phi_density hK).2]
  simp

/-- The exact attainable output is the maximally entangled physical state,
    not just a unit score in a relaxed protocol model. -/
theorem exact_entangled_state_iff{m r K:ℕ}(hm:0<m)(hK:0<K):
    Reach m (finWire K) (finWire K) r (phi K) ↔ (K:ℝ)≤Cconst m^r:=by
  have hKr:(0:ℝ)<K:=by exact_mod_cast hK
  constructor
  · intro h
    have hu:pairing (phi K) (phi K)≤fidelityOpt m r K:=
      (platypus_exact_PPT_fidelity (r:=r) hm hK).1 _ h
    rw[phi_self_pair hK] at hu
    have he:1≤Cconst m^r/(K:ℝ):=hu.trans (fidelityOpt_le_ratio m r K)
    have hh:1*(K:ℝ)≤Cconst m^r:=(le_div_iff₀ hKr).1 he
    simpa using hh
  · intro hk
    let X:=powBip (omegaState m) r
    have hX:density X:=powBip_density (omega_density hm) r
    have h:=omega_powers_reachable hm r
    by_cases h1:K=1
    · subst K
      let L:QMap (Reg (Label m) r×Reg (Label m) r) (Target 1):=eraseOne
      have e:=@Reach.step m (powWire (labWire m) r) (powWire (labWire m) r) (finWire 1) (finWire 1) r _ L eraseOne_PT h
      change Reach m (finWire 1) (finWire 1) r (eraseOne X) at e
      rwa[eraseOne_exact_state X hX] at e
    · have hgt:1<K:=by omega
      let Q:=multiTest m r K
      let L:=distill K Q
      have f:fidelityOpt m r K=1:=by
        unfold fidelityOpt
        apply min_eq_left
        apply (le_div_iff₀ hKr).2
        simpa using hk
      have hQ:(Q*X).trace=1:=by
        change (multiTest m r K*powBip (omegaState m) r).trace=1
        rw[multiTest_trace_pair hm,f,Complex.ofReal_one]
      have e:=@Reach.step m (powWire (labWire m) r) (powWire (labWire m) r) (finWire K) (finWire K) r _ L
        (distill_PPT hgt (multiTest_effect hm) (multiTest_bound hm hK)) h
      change Reach m (finWire K) (finWire K) r (distill K Q X) at e
      rwa[distill_exact_state hgt Q X hX hQ] at e

theorem exact_largest_dimension{m r:ℕ}(hm:0<m):
    let K:=⌊Cconst m^r⌋₊
    0<K ∧ Reach m (finWire K) (finWire K) r (phi K) ∧
    ∀ K':ℕ,0<K'→Reach m (finWire K') (finWire K') r (phi K')→K'≤K:=by
  have hc:1≤Cconst m:=by unfold Cconst;linarith[rconst_pos hm]
  have hp:1≤Cconst m^r:=one_le_pow₀ hc
  let K:=⌊Cconst m^r⌋₊
  have hk:1≤K:=Nat.le_floor (by simpa using hp)
  have hK:0<K:=by omega
  refine ⟨hK,(exact_entangled_state_iff hm hK).2 (Nat.floor_le (by linarith)),?_⟩
  intro K' hk' h
  exact Nat.le_floor ((exact_entangled_state_iff hm hk').1 h)

/-- A dimension growing at any per-use base a>C has exponentially
    vanishing fidelity, with no dimension-dependent prefactors. -/
theorem strong_converse_exponential{m r K:ℕ}(hm:0<m)(hK:0<K){a:ℝ}(ha:Cconst m<a)
    (hsize:a^r≤(K:ℝ)){X:Op (Target K)}(h:Reach m (finWire K) (finWire K) r X):
    pairing (phi K) X≤(Cconst m/a)^r:=by
  have ha0:0<a:=(Cconst_pos hm).trans ha
  have hu:pairing (phi K) X≤fidelityOpt m r K:=
    (platypus_exact_PPT_fidelity (r:=r) hm hK).1 X h
  calc
    _≤Cconst m^r/(K:ℝ):=hu.trans (fidelityOpt_le_ratio m r K)
    _≤Cconst m^r/a^r:=div_le_div_of_nonneg_left (pow_nonneg (Cconst_pos hm).le _) (pow_pos ha0 _) hsize
    _=_:=by rw[div_pow]

#print axioms exact_entangled_state_iff
#print axioms exact_largest_dimension
#print axioms strong_converse_exponential
end
end PlatypusPPT
