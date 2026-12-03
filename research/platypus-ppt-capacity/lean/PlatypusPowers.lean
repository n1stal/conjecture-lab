module
public import PlatypusInput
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
set_option maxHeartbeats 2400000
variable {A B C D:Type}[Fintype A][DecidableEq A][Fintype B][DecidableEq B][Fintype C][DecidableEq C][Fintype D][DecidableEq D]

theorem trR_btensor {X:Op (A×B)}{Y:Op (C×D)}(hx:X.PosSemidef)(hy:Y.PosSemidef):
    trR (btensor X Y)=trR X*trR Y:=by
  unfold trR;rw[trace_btensor,Complex.mul_re]
  rw[←(Complex.nonneg_iff.mp hx.trace_nonneg).2]
  ring

theorem budget_btensor {X:Op (A×B)}{Y:Op (C×D)}{s t:ℝ}(hx:budget X s)(hy:budget Y t):
    budget (btensor X Y) (s*t):=by
  obtain ⟨P,Q,hP,hQ,rfl,h1⟩:=hx
  obtain ⟨U,V,hU,hV,rfl,h2⟩:=hy
  refine ⟨btensor P U+btensor Q V,btensor P V+btensor Q U,
    (btensor_psd hP hU).add (btensor_psd hQ hV),
    (btensor_psd hP hV).add (btensor_psd hQ hU),?_,?_⟩
  · simp only[btensor_sub_left,btensor_sub_right];abel
  · rw[trR_add,trR_add,trR_btensor hP hU,trR_btensor hQ hV,trR_btensor hP hV,trR_btensor hQ hU]
    calc
      _=(trR P+trR Q)*(trR U+trR V):=by ring
      _≤s*t:=mul_le_mul h1 h2 (add_nonneg (psd_traceReal hU) (psd_traceReal hV))
        (le_trans (add_nonneg (psd_traceReal hP) (psd_traceReal hQ)) h1)

def Reg(L:Type):ℕ→Type
  | 0 => PUnit
  | n+1 => L×Reg L n

instance regFintype {L:Type}[Fintype L] : (n:ℕ)→Fintype (Reg L n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n+1 => @instFintypeProd L (Reg L n) _ (regFintype n)

instance regEq {L:Type}[DecidableEq L] : (n:ℕ)→DecidableEq (Reg L n)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | n+1 => @instDecidableEqProd L (Reg L n) _ (regEq n)

def powBip (X:Op (A×B)) : (r:ℕ)→Op (Reg A r×Reg B r)
  | 0 => 1
  | r+1 => btensor X (powBip X r)

theorem powBip_density {X:Op (A×B)}(hX:density X)(r:ℕ):density (powBip X r):=by
  induction r with
  | zero =>
    change density (1:Op (PUnit×PUnit))
    exact ⟨Matrix.PosSemidef.one,by simp⟩
  | succ r ih =>
    change density (btensor X (powBip X r))
    exact density_btensor hX ih

theorem powBip_effect {X:Op (A×B)}(hX:effect X)(r:ℕ):effect (powBip X r):=by
  induction r with
  | zero =>
    change effect (1:Op (PUnit×PUnit))
    exact ⟨Matrix.PosSemidef.one,by simpa using (Matrix.PosSemidef.zero (n:=PUnit×PUnit) (R:=ℂ))⟩
  | succ r ih =>
    change effect (btensor X (powBip X r))
    exact effect_btensor hX ih

theorem powBip_pt (X:Op (A×B))(r:ℕ):pt (powBip X r)=powBip (pt X) r:=by
  induction r with
  | zero => exact pt_one
  | succ r ih =>
    change pt (btensor X (powBip X r))=btensor (pt X) (powBip (pt X) r)
    rw[btensor_pt,ih]

theorem powBip_bounded {X:Op (A×B)}{s:ℝ}(hX:bounded X s)(r:ℕ):bounded (powBip X r) (s^r):=by
  induction r with
  | zero =>
    rw[pow_zero]
    change bounded (1:Op (PUnit×PUnit)) 1
    constructor
    · simpa using (Matrix.PosSemidef.zero (n:=PUnit×PUnit) (R:=ℂ))
    · simpa only[Complex.ofReal_one,one_smul] using (Matrix.PosSemidef.one (n:=PUnit×PUnit) (R:=ℂ)).add Matrix.PosSemidef.one
  | succ r ih =>
    rw[pow_succ']
    change bounded (btensor X (powBip X r)) (s*s^r)
    exact bounded_btensor hX ih

theorem powBip_trace_pair (X Y:Op (A×B))(r:ℕ):
    (powBip X r*powBip Y r).trace=(X*Y).trace^r:=by
  induction r with
  | zero =>
    change ((1:Op (PUnit×PUnit))*1).trace=(X*Y).trace^0
    simp
  | succ r ih =>
    change (btensor X (powBip X r)*btensor Y (powBip Y r)).trace=(X*Y).trace^(r+1)
    rw[btensor_mul,trace_btensor,ih,pow_succ']

def fidelityOpt(m r K:ℕ):ℝ:=min 1 (Cconst m^r/(K:ℝ))
def multiTest(m r K:ℕ):Op (Reg (Label m) r×Reg (Label m) r):=
  (fidelityOpt m r K:ℂ) • powBip (witness m) r

theorem fidelityOpt_nonneg{m r K:ℕ}(hm:0<m):0≤fidelityOpt m r K:=by
  unfold fidelityOpt
  exact le_min zero_le_one (div_nonneg (pow_nonneg (Cconst_pos hm).le _) (Nat.cast_nonneg _))
theorem fidelityOpt_le_one(m r K:ℕ):fidelityOpt m r K≤1:=min_le_left _ _
theorem fidelityOpt_le_ratio(m r K:ℕ):fidelityOpt m r K≤Cconst m^r/(K:ℝ):=min_le_right _ _

theorem multiTest_effect{m r K:ℕ}(hm:0<m):effect (multiTest m r K):=
  effect_scaled (powBip_effect (witness_effect hm) r) (fidelityOpt_nonneg hm) (fidelityOpt_le_one m r K)

theorem multiTest_bound{m r K:ℕ}(hm:0<m)(hK:0<K):
    bounded (pt (multiTest m r K)) (1/(K:ℝ)):=by
  unfold multiTest
  rw[pt_smul,powBip_pt]
  have h:=bounded_scaled (powBip_bounded (pt_witness_bound hm) r) (fidelityOpt_nonneg (r:=r) (K:=K) hm)
  apply bounded_mono h
  have hm0:=pow_nonneg (kconst_pos hm).le r
  have hh:=mul_le_mul_of_nonneg_right (fidelityOpt_le_ratio m r K) hm0
  calc
    _≤(Cconst m^r/(K:ℝ))*kconst m^r:=hh
    _=(Cconst m^r*kconst m^r)/(K:ℝ):=by ring
    _=1/(K:ℝ):=by rw[←mul_pow,Ck_mul hm,one_pow]

theorem multiTest_pair{m r K:ℕ}(hm:0<m):
    pairing (multiTest m r K) (powBip (omegaState m) r)=fidelityOpt m r K:=by
  unfold multiTest pairing
  rw[Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,powBip_trace_pair,witness_trace_pair hm]
  simp

#print axioms multiTest_effect
#print axioms multiTest_bound
#print axioms multiTest_pair
end
end PlatypusPPT
