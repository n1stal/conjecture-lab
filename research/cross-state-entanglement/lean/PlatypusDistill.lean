module
public import PlatypusPowers
import Mathlib.Tactic.FieldSimp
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
set_option maxRecDepth 4000
set_option maxHeartbeats 2400000

variable {A B:Type}[Fintype A][DecidableEq A][Fintype B][DecidableEq B]
abbrev Target(K:ℕ):Type:=Fin K×Fin K
def eqKet(K:ℕ):Target K→ℂ:=fun p=>if p.1=p.2 then 1 else 0
def phi(K:ℕ):Op (Target K):=(1/(K:ℂ)) • ketProj (eqKet K)
def swapK(K:ℕ):Op (Target K):=fun p q=>if p.swap=q then 1 else 0

theorem eqKet_norm(K:ℕ):inner (eqKet K) (eqKet K)=(K:ℂ):=by
  simp[inner,eqKet,Fintype.sum_prod_type,apply_ite conj,ite_mul]
theorem phi_psd(K:ℕ):(phi K).PosSemidef:=by
  unfold phi
  rw[←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_div]
  exact psd_smul_real (ketProj_psd _) (div_nonneg zero_le_one (Nat.cast_nonneg _))
theorem phi_idem{K:ℕ}(hK:0<K):phi K*phi K=phi K:=by
  unfold phi
  rw[Matrix.smul_mul,Matrix.mul_smul,proj_mul_proj,eqKet_norm,←proj_outer,smul_smul,smul_smul]
  congr 1
  have h:(K:ℂ)≠0:=by exact_mod_cast hK.ne'
  field_simp[h]

theorem phi_density{K:ℕ}(hK:0<K):density (phi K):=by
  refine ⟨phi_psd K,?_⟩
  unfold phi
  rw[Matrix.trace_smul,proj_outer,trace_outer,eqKet_norm,smul_eq_mul]
  exact div_mul_cancel₀ _ (by exact_mod_cast hK.ne')

theorem phi_effect{K:ℕ}(hK:0<K):effect (phi K):=
  ⟨phi_psd K,projector_complement_psd (phi_psd K).isHermitian (phi_idem hK)⟩

theorem pt_phi(K:ℕ):pt (phi K)=(1/(K:ℂ)) • swapK K:=by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only[phi,swapK,pt_apply,Matrix.smul_apply,smul_eq_mul,proj_outer,outer_apply,eqKet,Prod.fst_swap,
    Prod.snd_swap,Prod.mk.injEq]
  by_cases ha:a=d <;> by_cases hb:c=b <;> simp_all[eq_comm]

theorem swapK_herm(K:ℕ):(swapK K).IsHermitian:=by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only[swapK,Matrix.conjTranspose_apply,Complex.star_def,Prod.swap_prod_mk,Prod.mk.injEq]
  by_cases ha:a=d <;> by_cases hb:c=b <;> simp_all[eq_comm]

theorem swapK_square(K:ℕ):swapK K*swapK K=1:=by
  ext p q
  simp only[Matrix.mul_apply,swapK,Matrix.one_apply]
  calc
    _ = ∑j:Target K, if p.swap=j then (if j.swap=q then (1:ℂ) else 0) else 0 := by
      apply sum_congr rfl
      intro j _
      by_cases h:p.swap=j <;> simp[h]
    _ = _ := by simp[Finset.sum_ite_eq',Prod.swap_swap]

theorem swapK_bounded(K:ℕ):bounded (swapK K) 1:=by
  constructor
  · simp only[Complex.ofReal_one,one_smul]
    have he: ((1:Op (Target K))-swapK K)ᴴ*(1-swapK K)=(2:ℂ) • (1-swapK K):=by
      rw[Matrix.conjTranspose_sub,Matrix.conjTranspose_one,(swapK_herm K).eq]
      calc
        _=1-swapK K-swapK K+swapK K*swapK K:=by noncomm_ring
        _=_:=by rw[swapK_square];ext i j;simp;ring
    have h:=Matrix.posSemidef_conjTranspose_mul_self ((1:Op (Target K))-swapK K)
    rw[he] at h
    have h' := psd_smul_real h (by norm_num : (0:ℝ)≤1/2)
    simpa[smul_smul] using h'
  · simp only[Complex.ofReal_one,one_smul]
    have he: ((1:Op (Target K))+swapK K)ᴴ*(1+swapK K)=(2:ℂ) • (1+swapK K):=by
      rw[Matrix.conjTranspose_add,Matrix.conjTranspose_one,(swapK_herm K).eq]
      calc
        _=1+swapK K+swapK K+swapK K*swapK K:=by noncomm_ring
        _=_:=by rw[swapK_square];ext i j;simp;ring
    have h:=Matrix.posSemidef_conjTranspose_mul_self ((1:Op (Target K))+swapK K)
    rw[he] at h
    have h' := psd_smul_real h (by norm_num : (0:ℝ)≤1/2)
    simpa[smul_smul] using h'

def orthState(K:ℕ):Op (Target K):=(1/((K:ℂ)^2-1)) • (1-phi K)

theorem Kfacts{K:ℕ}(hK:1<K):
    (K:ℂ)≠0 ∧ (K:ℂ)+1≠0 ∧ (K:ℂ)-1≠0 ∧ (K:ℂ)^2-1≠0:=by
  have h:(1:ℝ)<K:=by exact_mod_cast hK
  have h0:(0:ℝ)<K:=by linarith
  have h1:(0:ℝ)<(K:ℝ)+1:=by linarith
  have h2:(0:ℝ)<(K:ℝ)-1:=by linarith
  have h3:(0:ℝ)<(K:ℝ)^2-1:=by nlinarith
  exact ⟨by exact_mod_cast h0.ne',by exact_mod_cast h1.ne',by exact_mod_cast h2.ne',by exact_mod_cast h3.ne'⟩

theorem orth_density{K:ℕ}(hK:1<K):density (orthState K):=by
  have h0:0<K:=by omega
  refine ⟨?_,?_⟩
  · unfold orthState
    have e:(1/((K:ℂ)^2-1))=(((1/((K:ℝ)^2-1)):ℝ):ℂ):=by push_cast; rfl
    rw[e]
    apply psd_smul_real (phi_effect h0).2
    have hh:(1:ℝ)<K:=by exact_mod_cast hK
    exact div_nonneg zero_le_one (by nlinarith)
  · unfold orthState
    rw[Matrix.trace_smul,Matrix.trace_sub,(phi_density h0).2,smul_eq_mul]
    have h:(1:Op (Target K)).trace=(K:ℂ)^2:=by simp[Matrix.trace_one,Fintype.card_prod,pow_two]
    rw[h]
    exact div_mul_cancel₀ _ (Kfacts hK).2.2.2

theorem phi_orth_zero{K:ℕ}(hK:1<K):phi K*orthState K=0:=by
  unfold orthState
  rw[Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_one,phi_idem (by omega : 0<K),sub_self,smul_zero]

/-- Standard isotropic measure-and-prepare operation, not a PPT relaxation. -/
def distill(K:ℕ)(Q:Op (A×B)):QMap (A×B) (Target K):=
  measurePrepare Q (phi K)+measurePrepare (1-Q) (orthState K)

theorem distill_CP{K:ℕ}(hK:1<K){Q:Op (A×B)}(hQ:effect Q):CP (distill K Q):=
  (measurePrepare_CP hQ.1 (phi_psd K)).add (measurePrepare_CP hQ.2 (orth_density hK).1)
theorem distill_TP{K:ℕ}(hK:1<K)(Q:Op (A×B)):TP (distill K Q):=by
  intro X
  change ((Q*X).trace • phi K+((1-Q)*X).trace • orthState K).trace=X.trace
  rw[Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,(phi_density (by omega : 0<K)).2,
    (orth_density hK).2]
  simp[Matrix.sub_mul,smul_eq_mul,Matrix.trace_sub]

def Aplus(K:ℕ)(Q:Op (A×B)):Op (A×B):=(1/((K:ℂ)*((K:ℂ)+1))) • (1+(K:ℂ) • pt Q)
def Aminus(K:ℕ)(Q:Op (A×B)):Op (A×B):=(1/((K:ℂ)*((K:ℂ)-1))) • (1-(K:ℂ) • pt Q)
def symP(K:ℕ):Op (Target K):=(1/2:ℂ) • (1+swapK K)
def antiP(K:ℕ):Op (Target K):=(1/2:ℂ) • (1-swapK K)

theorem symP_psd(K:ℕ):(symP K).PosSemidef:=by
  unfold symP
  have h:(1+swapK K).PosSemidef:=by simpa using (swapK_bounded K).2
  exact h.smul (by norm_num[Complex.nonneg_iff])
theorem antiP_psd(K:ℕ):(antiP K).PosSemidef:=by
  unfold antiP
  have h:(1-swapK K).PosSemidef:=by simpa using (swapK_bounded K).1
  exact h.smul (by norm_num[Complex.nonneg_iff])

theorem K_scaled_bounds{K:ℕ}(hK:1<K){Q:Op (A×B)}(hQ:bounded (pt Q) (1/(K:ℝ))):
    (1-(K:ℂ) • pt Q).PosSemidef ∧ (1+(K:ℂ) • pt Q).PosSemidef:=by
  have h0:(0:ℝ)<K:=by exact_mod_cast (by omega : 0<K)
  have h:=bounded_scaled hQ h0.le
  have e:(K:ℝ)*(1/(K:ℝ))=1:=by field_simp[h0.ne']
  rw[e] at h
  exact ⟨by simpa using h.1,by simpa using h.2⟩
theorem Aplus_psd{K:ℕ}(hK:1<K){Q:Op (A×B)}(hQ:bounded (pt Q) (1/(K:ℝ))):
    (Aplus K Q).PosSemidef:=by
  unfold Aplus
  simp only[←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_add,←Complex.ofReal_mul,←Complex.ofReal_div]
  apply psd_smul_real
  · simpa only[Complex.ofReal_natCast] using (K_scaled_bounds hK hQ).2
  · have h:(1:ℝ)<K:=by exact_mod_cast hK
    positivity
theorem Aminus_psd{K:ℕ}(hK:1<K){Q:Op (A×B)}(hQ:bounded (pt Q) (1/(K:ℝ))):
    (Aminus K Q).PosSemidef:=by
  unfold Aminus
  simp only[←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_mul,←Complex.ofReal_div]
  apply psd_smul_real
  · simpa only[Complex.ofReal_natCast] using (K_scaled_bounds hK hQ).1
  · have h:(1:ℝ)<K:=by exact_mod_cast hK
    exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))

theorem pt_orthState(K:ℕ):pt (orthState K)=(1/((K:ℂ)^2-1)) • (1-(1/(K:ℂ)) • swapK K):=by
  simp[orthState,pt_phi]

theorem distill_pt_decomp{K:ℕ}(hK:1<K)(Q:Op (A×B)):
    ptConj (distill K Q)=measurePrepare (Aplus K Q) (symP K)+measurePrepare (Aminus K Q) (antiP K):=by
  ext X i j
  change pt ((Q*pt X).trace • phi K+((1-Q)*pt X).trace • orthState K) i j=
    (((Aplus K Q*X).trace • symP K)+((Aminus K Q*X).trace • antiP K)) i j
  rw[pt_add,pt_smul,pt_smul,pt_phi,pt_orthState,←trace_pt_pair Q X,←trace_pt_pair (1-Q) X,pt_sub,pt_one]
  simp only[Aplus,Aminus,symP,antiP,Matrix.smul_mul,Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul,
    Matrix.trace_smul,Matrix.trace_add,Matrix.trace_sub,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  obtain ⟨h0,h1,h2,h3⟩:=Kfacts hK
  field_simp[h0,h1,h2,h3] <;> ring

theorem distill_PPT{K:ℕ}(hK:1<K){Q:Op (A×B)}(hQ:effect Q)(hb:bounded (pt Q) (1/(K:ℝ))):
    PPTMap (distill K Q):=by
  refine ⟨distill_CP hK hQ,distill_TP hK Q,?_⟩
  rw[distill_pt_decomp hK Q]
  exact (measurePrepare_CP (Aplus_psd hK hb) (symP_psd K)).add (measurePrepare_CP (Aminus_psd hK hb) (antiP_psd K))

theorem distill_fidelity{K:ℕ}(hK:1<K)(Q X:Op (A×B)):
    pairing (phi K) (distill K Q X)=pairing Q X:=by
  change (phi K*((Q*X).trace • phi K+((1-Q)*X).trace • orthState K)).trace.re=(Q*X).trace.re
  rw[Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,phi_idem (by omega : 0<K),phi_orth_zero hK,smul_zero,add_zero,
    Matrix.trace_smul,(phi_density (by omega : 0<K)).2,smul_eq_mul,mul_one]

theorem upper_fidelity{m r K:ℕ}(hm:0<m)(hK:0<K){X:Op (Target K)}
    (hX:density X)(hb:budget (pt X) (Cconst m^r)):pairing (phi K) X≤fidelityOpt m r K:=by
  unfold fidelityOpt
  apply le_min
  · exact effect_pair_le hX (phi_effect hK)
  · have h:=budget_pair_le hb (swapK_bounded K)
    have e:pairing (phi K) X=(1/(K:ℝ))*pairing (swapK K) (pt X):=by
      calc
        _=pairing (pt (phi K)) (pt X):=by rw[pairing_pt,pt_pt]
        _=_:=by rw[pt_phi,←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_div,pairing_smul_left]
    rw[e]
    simpa[div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_left h (div_nonneg zero_le_one (Nat.cast_nonneg K))

#print axioms distill_PPT
#print axioms distill_fidelity
#print axioms upper_fidelity
end
end PlatypusPPT
