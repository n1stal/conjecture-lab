module

public import EBMagic.PhysicalCore
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section


namespace EBMagic
open scoped BigOperators ComplexConjugate Matrix
set_option maxRecDepth 12000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
noncomputable def conjPauli (x z:G) (A:Op):Op := fun i j=> (ch z (i+j):ℂ)*A (i+x) (j+x)
lemma raw_adjoint_apply (x z:G)(i j:G) : (raw x z)ᴴ i j = if j=i+x then (ch z i:ℂ) else 0 := by
  simp [Matrix.conjTranspose_apply,raw,Complex.star_def,apply_ite conj]
lemma raw_mul_adjoint (x z:G)(A:Op) : raw x z * A * (raw x z)ᴴ=conjPauli x z A := by
  classical
  have he (i j:G) : i=j+x ↔ j=i+x := by
    constructor <;> intro h
    · rw[h,add_cancel_two]
    · rw[h,add_cancel_two]
  have hleft (i j:G) : (raw x z * A) i j = (ch z (i+x):ℂ)*A (i+x) j := by
    rw [Matrix.mul_apply]
    simp_rw [raw,he i,ite_mul,zero_mul]
    rw [Finset.sum_eq_single (i+x)]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [raw_adjoint_apply,hleft,he j, mul_ite,mul_zero]
  rw [Finset.sum_eq_single (j+x)]
  · simp only [ite_true,conjPauli]
    have hg:(i+x)+(j+x)=i+j:=by
      calc
        _ = (i+j)+(x+x) := by ac_rfl
        _ = _ := by simp
    have hc:(ch z (i+x):ℂ)*(ch z (j+x):ℂ)=(ch z (i+j):ℂ):=by
      rw[←Complex.ofReal_mul,←ch_add_right,hg]
    calc
      _=(↑(ch z (i+x))*↑(ch z (j+x)))*A (i+x) (j+x):=by ring
      _=_:=by rw[hc]
  · intro b _ hb; simp [hb]
  · simp

/-- Rank-one projectors in the Pauli orbit of the real normalized seed. -/
noncomputable def prepVec (ψ:G→ℝ)(x z:G):Ket := fun i=> ((ch z (i+x) * ψ (i+x):ℝ):ℂ)
noncomputable def prep (ψ:G→ℝ)(x z:G):Op := pure (prepVec ψ x z)
lemma prep_entry (ψ:G→ℝ)(x z i j:G) : prep ψ x z i j = ((ch z (i+j)*ψ (i+x)*ψ (j+x):ℝ):ℂ) := by
  unfold prep pure outer prepVec
  simp only [Complex.star_def,Complex.conj_ofReal,←Complex.ofReal_mul]
  apply congrArg (fun r:ℝ=>(r:ℂ))
  have hg:(i+x)+(j+x)=i+j:=by
    rw[show (i+x)+(j+x)=(i+j)+(x+x) by ac_rfl,add_self,add_zero]
  calc
    _=(ch z (i+x)*ch z (j+x))*ψ (i+x)*ψ (j+x):=by ring
    _=_:=by rw[←ch_add_right,hg]
lemma prep_norm (ψ:G→ℝ)(hn:∑ i:G,ψ i*ψ i=1)(x z:G):ketNorm (prepVec ψ x z)=1:=by
  unfold ketNorm prepVec
  simp only[Complex.normSq_ofReal]
  have h (i:G):(ch z (i+x)*ψ (i+x))*(ch z (i+x)*ψ (i+x))=ψ (i+x)*ψ (i+x):=by
    calc
      _=(ch z (i+x)*ch z (i+x))*(ψ (i+x)*ψ (i+x)):=by ring
      _=_:=by rw[ch_sq,one_mul]
  simp_rw[←pow_two,pow_two,h]
  rw[sum_shift (fun i=>ψ i*ψ i) x,hn]
lemma add_eq_zero_iff_eq (i j:G):i+j=0↔i=j:=by
  constructor
  · intro h
    have hh:=congrArg (fun k:G=>k+j) h
    simpa[add_cancel_two] using hh
  · intro h;rw[h,add_self]
lemma prep_sum (ψ:G→ℝ)(hn:∑ i:G,ψ i*ψ i=1): (∑ x:G,∑ z:G,prep ψ x z)=(128:ℂ) • (1:Op) := by
  classical
  ext i j
  simp only[Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  simp_rw[prep_entry,←Complex.ofReal_sum]
  have h (x:G):(∑ z:G,ch z (i+j)*ψ (i+x)*ψ (j+x))=
      (∑z:G,ch z (i+j))*ψ (i+x)*ψ (j+x):=by simp_rw[Finset.sum_mul]
  simp_rw[h,sum_ch_left,add_eq_zero_iff_eq]
  by_cases hij:i=j
  · subst j
    simp only[ite_true,Matrix.one_apply_eq,mul_one]
    have he:(∑x:G,(128:ℝ)*ψ (i+x)*ψ (i+x))=128:=by
      have h (x:G):(128:ℝ)*ψ (i+x)*ψ (i+x)=128*(ψ (x+i)*ψ (x+i)):=by rw[add_comm i x];ring
      simp_rw[h,←Finset.mul_sum,sum_shift (fun x=>ψ x*ψ x) i,hn,mul_one]
    rw[he];norm_num
  · simp[hij,Matrix.one_apply]
noncomputable def prob (ψ:G→ℝ)(a b:G):ℝ := (walsh (fun v=>ψ v*ψ (v+a)) b)^2/128
lemma prob_nonneg (ψ:G→ℝ)(a b:G):0≤prob ψ a b:=by unfold prob;positivity
lemma prob_sum (ψ:G→ℝ)(hn:∑i:G,ψ i*ψ i=1):(∑ a:G,∑ b:G,prob ψ a b)=1:=by
  have h (a:G):(∑ b:G,prob ψ a b)=∑v:G,(ψ v*ψ (v+a))*(ψ v*ψ (v+a)):=by
    unfold prob
    simp_rw[←Finset.sum_div,pow_two,walsh_parseval]
    ring
  simp_rw[h]
  rw[Finset.sum_comm]
  have he (v:G):(∑a:G,(ψ v*ψ (v+a))*(ψ v*ψ (v+a)))=ψ v*ψ v:=by
    calc
      _=(ψ v*ψ v)*(∑a:G,ψ (a+v)*ψ (a+v)):=by
        rw[Finset.mul_sum]
        apply Finset.sum_congr rfl;intro a _
        rw[add_comm v a];ring
      _=_:=by rw[sum_shift (fun a=>ψ a*ψ a) v,hn,mul_one]
  simp_rw[he]
  exact hn
noncomputable def channel (ψ:G→ℝ)(ρ:Op):Op := (1/128:ℂ) • ∑ x:G,∑ z:G, (tracePair (prep ψ x z) ρ) • prep ψ x z
noncomputable def pauliMix (ψ:G→ℝ)(ρ:Op):Op := ∑ a:G,∑ b:G, (prob ψ a b:ℂ) • conjPauli a b ρ
#print axioms prep_sum
#print axioms prob_sum
end EBMagic
