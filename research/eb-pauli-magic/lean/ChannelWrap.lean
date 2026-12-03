import ChannelIdentity
import WitnessEval
namespace EBMagic
open scoped BigOperators ComplexConjugate Matrix
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
/-- Exact finite measure-and-prepare criterion, with rank-one effects/preparations. -/
def IsRankOneEB (N:Op→Op):Prop := ∃ (E Q:G×G→Op),
  (∀ a,∃ v:Ket,E a=pure v) ∧ (∀ a,∃ v:Ket,ketNorm v=1 ∧ Q a=pure v) ∧
  (∑ a:G×G,E a)=1 ∧ ∀ρ:Op,N ρ=∑ a:G×G,tracePair (E a) ρ • Q a
/-- Genuine convex mixture of conjugations by raw tensor Paulis. -/
def IsPauli (N:Op→Op):Prop :=∃ p:G×G→ℝ,(∀ a,0≤p a)∧(∑ a,p a)=1∧∀ρ:Op,N ρ=∑ a:G×G,(p a:ℂ) • (raw a.1 a.2*ρ*(raw a.1 a.2)ᴴ)
lemma channel_EB (ψ:G→ℝ)(hn:∑i:G,ψ i*ψ i=1):IsRankOneEB (channel ψ):=by
  classical
  refine ⟨fun a=>(1/128:ℂ) • prep ψ a.1 a.2,fun a=>prep ψ a.1 a.2,?_,?_,?_,?_⟩
  · intro a
    let q:ℝ:=Real.sqrt (1/128)
    refine ⟨fun i=>(q:ℂ)*prepVec ψ a.1 a.2 i,?_⟩
    ext i j
    change (1/128:ℂ)*(prepVec ψ a.1 a.2 i * star (prepVec ψ a.1 a.2 j)) =
      ((q:ℂ)*prepVec ψ a.1 a.2 i) * star ((q:ℂ)*prepVec ψ a.1 a.2 j)
    have h:((q:ℂ)*(q:ℂ))=1/128:=by
      rw[←Complex.ofReal_mul,←pow_two]
      have hq:q^2=1/128:=Real.sq_sqrt (by norm_num)
      rw[hq]; norm_num
    simp only[star_mul,Complex.star_def,Complex.conj_ofReal]
    calc
      _=((q:ℂ)*(q:ℂ))*(prepVec ψ a.1 a.2 i * conj (prepVec ψ a.1 a.2 j)) :=by rw[h]
      _=_:=by ring
  · intro a;exact ⟨prepVec ψ a.1 a.2,prep_norm ψ hn a.1 a.2,rfl⟩
  · rw[Fintype.sum_prod_type];simp_rw[←Finset.smul_sum]
    rw[prep_sum ψ hn,smul_smul];norm_num
  · intro ρ;rw[Fintype.sum_prod_type]
    simp_rw[tracePair_smul_left,←smul_smul,←Finset.smul_sum]
    rfl
lemma channel_IsPauli (ψ:G→ℝ)(hn:∑i:G,ψ i*ψ i=1):IsPauli (channel ψ):=by
  refine ⟨fun a=>prob ψ a.1 a.2,fun a=>prob_nonneg _ _ _,?_,?_⟩
  · rw[Fintype.sum_prod_type];exact prob_sum ψ hn
  · intro ρ;rw[channel_is_pauli,Fintype.sum_prod_type];simp_rw[raw_mul_adjoint];rfl
#print axioms channel_is_pauli
#print axioms channel_EB
#print axioms channel_IsPauli
end EBMagic
