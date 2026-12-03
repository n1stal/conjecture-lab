import Counterexample
import ChannelWrap
import ChoiSeparable
import StabilizerWitness
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
namespace EBMagic
open scoped BigOperators ComplexConjugate Matrix ComplexOrder
set_option maxRecDepth 10000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
/-- Positive trace-one density matrices on seven physical qubits. -/
def IsDensity (A:Op):Prop := A.PosSemidef ∧ A.trace=1
lemma pure_psd (v:Ket):(pure v).PosSemidef:=by
  exact Matrix.posSemidef_vecMulVec_self_star v
lemma pure_density (v:Ket)(h:ketNorm v=1):IsDensity (pure v):=by
  exact ⟨pure_psd v,stab_pure_trace v h⟩
/-- Literal finite quantum POVM and density preparations. -/
def IsMeasurePrepare (N:Op→Op):Prop:=∃ E Q:G×G→Op,
  (∀ a,(E a).PosSemidef) ∧ (∀ a,IsDensity (Q a)) ∧ (∑ a,E a)=1 ∧
  ∀ ρ:Op,N ρ=∑a,Matrix.trace (E a*ρ) • Q a
lemma rank_one_EB_physical {N:Op→Op}(h:IsRankOneEB N):IsMeasurePrepare N:=by
  obtain ⟨E,Q,he,hq,hs,hm⟩:=h
  refine ⟨E,Q,?_,?_,hs,?_⟩
  · intro a;obtain ⟨v,hv⟩:=he a;rw[hv];exact pure_psd v
  · intro a;obtain ⟨v,hn,hv⟩:=hq a;rw[hv];exact pure_density v hn
  · intro ρ;simpa only[tracePair_eq] using hm ρ
lemma raw_unitary (x z:G):raw x z*(raw x z)ᴴ=1:=by
  have h:=raw_mul_adjoint x z (1:Op)
  rw[mul_one] at h
  rw[h]
  ext i j
  unfold conjPauli
  by_cases he:i=j
  · subst j;simp only[add_self,ch_zero_right,Complex.ofReal_one,one_mul,Matrix.one_apply_eq]
  · have he2:i+x≠j+x:=fun h=>he (add_right_cancel h)
    simp[Matrix.one_apply,he,he2]
lemma raw_adj_unitary (x z:G):(raw x z)ᴴ*raw x z=1:=mul_eq_one_comm.mp (raw_unitary x z)
lemma pauli_maps_density {N:Op→Op}(h:IsPauli N){ρ:Op}(hρ:IsDensity ρ):IsDensity (N ρ):=by
  obtain ⟨p,hp,hpsum,hm⟩:=h
  rw[hm ρ]
  constructor
  · apply Matrix.posSemidef_sum
    intro a _
    have hc:=hρ.1.mul_mul_conjTranspose_same (raw a.1 a.2)
    exact hc.smul (Complex.nonneg_iff.2 ⟨by simpa using hp a,by simp⟩)
  · have ht (a:G×G):Matrix.trace (raw a.1 a.2*ρ*(raw a.1 a.2)ᴴ)=1:=by
      rw[Matrix.trace_mul_cycle,raw_adj_unitary,one_mul,hρ.2]
    simp_rw[Matrix.trace_sum,Matrix.trace_smul,ht,smul_eq_mul,mul_one]
    rw[←Complex.ofReal_sum,hpsum];norm_num
#print axioms rank_one_EB_physical
#print axioms pauli_maps_density
end EBMagic
