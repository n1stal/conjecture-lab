module
public import ProfileRoot
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder
namespace PlatypusPPT
namespace General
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

variable {m N:ℕ}{A B:Wire}

def countExp (w:Coeff m) (k:Count m N):ℝ:=∑i:Fin m,((k i).val:ℝ)*w i
def pairExp (g f:Coeff m) (t:CT m N):ℝ:=countExp g t.1+countExp f t.2

theorem countExp_const (w:ℝ) (k:Count m N):
    countExp (fun _=>w) k=(total k:ℝ)*w:=by
  unfold countExp total
  rw[←Finset.sum_mul];push_cast;rfl

theorem countExp_add (g f:Coeff m) (k:Count m N):
    countExp (fun i=>g i+f i) k=countExp g k+countExp f k:=by simp[countExp,mul_add,sum_add_distrib]
theorem countExp_neg (g:Coeff m) (k:Count m N):
    countExp (fun i=>-g i) k=-countExp g k:=by simp[countExp]
theorem countExp_smul (g:Coeff m) (h:ℝ) (k:Count m N):
    countExp (fun i=>h*g i) k=h*countExp g k:=by
  unfold countExp;rw[Finset.mul_sum]
  exact sum_congr rfl fun i _=>by ring
theorem countExp_sub (g f:Coeff m) (k:Count m N):
    countExp (fun i=>g i-f i) k=countExp g k-countExp f k:=by simp[countExp,mul_sub,sum_sub_distrib]

theorem countExp_exp (g:Coeff m) (k:Count m N):
    countWeight (fun i=>Real.exp (g i/2)) k=Real.exp (countExp g k/2):=by
  unfold countWeight countExp
  rw[Finset.sum_div,Real.exp_sum]
  apply prod_congr rfl
  intro i _
  rw[←Real.exp_nat_mul]
  congr 1;ring

theorem pairWeight_exp (g f:Coeff m) (t:CT m N):
    pairWeight (fun i=>Real.exp (g i/2)) (fun i=>Real.exp (f i/2)) t *
    pairWeight (fun i=>Real.exp (g i/2)) (fun i=>Real.exp (f i/2)) t=
      Real.exp (pairExp g f t):=by
  unfold pairWeight pairExp
  simp only[countExp_exp,←Real.exp_add]
  congr 1;ring

theorem budget_scale_inv{I:Type}[Fintype I][DecidableEq I]{X:Op I}{a:ℝ}(ha:0<a)
    (h:budget ((a:ℂ) • X) 1):budget X (1/a):=by
  obtain ⟨P,Q,hP,hQ,he,ht⟩:=h
  have ha':0≤1/a:=div_nonneg zero_le_one ha.le
  refine ⟨((1/a:ℝ):ℂ) • P,((1/a:ℝ):ℂ) • Q,psd_smul_real hP ha',psd_smul_real hQ ha',?_,?_⟩
  · calc
      X=((1/a:ℝ):ℂ) • ((a:ℂ) • X):=by rw[smul_smul,←Complex.ofReal_mul,div_mul_cancel₀ _ ha.ne',Complex.ofReal_one,one_smul]
      _=_:=by rw[he,smul_sub]
  · simp only[trR_smul,←mul_add]
    simpa using mul_le_mul_of_nonneg_left ht ha'

def tiltInLog (z:Coeff m):Coeff m:=fun i=> -Real.log (1+z i)
def tiltOutLog{q:Coeff m}(c:RateRoot q):Coeff m:=fun i=> -c.logWeight i
def budgetScore{q:Coeff m}(c:RateRoot q) (t:CT m N):ℝ:=
    countExp (fun i=>Real.log (1+c.z i)) t.1+countExp c.logWeight t.2

theorem tilt_label_eq (z:Coeff m) (hz:∀i,0<z i) (i:Fin m):
    labelAmplitude m i*Real.exp (tiltInLog z i/2)=tiltedB z i:=by
  unfold labelAmplitude tiltInLog tiltedB v
  rw[one_mul,Real.sqrt_eq_rpow,←Real.exp_log (show 0<1/(1+z i) by exact one_div_pos.mpr (by linarith[hz i])),
    Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,Real.log_div (by norm_num) (show 1+z i≠0 by linarith[hz i]),Real.log_one]
  congr 1;ring

theorem tilt_flag_eq{q:Coeff m}(hq:probability q) (hp:∀i,0<q i) (c:RateRoot q) (i:Fin m):
    flagAmplitude q i*Real.exp (tiltOutLog c i/2)=tiltedA c.z i:=by
  have hmin:0<min (q i) c.lam:=lt_min (hp i) c.lam_pos
  unfold flagAmplitude tiltOutLog tiltedA RateRoot.logWeight
  rw[c.u_z hq,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow]
  rw[Real.rpow_def_of_pos (hp i),Real.rpow_def_of_pos hmin,←Real.exp_add,Real.log_div (hp i).ne' hmin.ne']
  congr 1;ring

theorem conditional_tilt_budget{q:Coeff m}(hq:probability q) (hp:∀i,0<q i)
    (c:RateRoot q) (p:Protocol m A B N) (t:CT m N):
    budget (pt (conditional N q p t)) (Real.exp (budgetScore c t)):=by
  let g:Coeff m:=fun i=>Real.exp (tiltInLog c.z i/2)
  let f:Coeff m:=fun i=>Real.exp (tiltOutLog c i/2)
  have ha:(fun i=>flagAmplitude q i*f i)=tiltedA c.z:=funext (tilt_flag_eq hq hp c)
  have hb:(fun i=>labelAmplitude m i*g i)=tiltedB c.z:=funext (tilt_label_eq c.z (c.z_pos hp))
  have hrec:=recordRun_scale (N:=N) (flagAmplitude q) (labelAmplitude m) g f p (le_refl N)
  rw[ha,hb] at hrec
  have hpt:=getCnt_budget (recordRun_budget N (tiltedA c.z) (tiltedB c.z) (tilt_cert c.z (c.z_pos hp)) p) t
  rw[←pt_getCnt,hrec,getCnt_scale,pt_smul] at hpt
  have hw:pairWeight g f t*pairWeight g f t=Real.exp (-budgetScore c t):=by
    unfold g f;rw[pairWeight_exp]
    congr 1
    unfold pairExp tiltInLog tiltOutLog budgetScore
    rw[countExp_neg,countExp_neg];ring
  rw[hw] at hpt
  change budget ((Real.exp (-budgetScore c t):ℂ) • pt (conditional N q p t)) 1 at hpt
  have h:=budget_scale_inv (Real.exp_pos _) hpt
  simpa[Real.exp_neg] using h

theorem conditional_overlap_mass{q:Coeff m}(hq:probability q){K:ℕ}(hK:0<K)
    (p:Protocol m (finWire K) (finWire K) N) (t:CT m N):
    pairing (phi K) (conditional N q p t)≤mass N q p t:=by
  have h:=psd_pairing (phi_effect hK).2 (conditional_psd hq p t)
  rw[pairing_sub_left,pairing_one_left] at h
  unfold mass;linarith

theorem conditional_overlap_budget{q:Coeff m}(hq:probability q) (hp:∀i,0<q i)
    (c:RateRoot q){K:ℕ}(hK:0<K) (p:Protocol m (finWire K) (finWire K) N) (t:CT m N):
    pairing (phi K) (conditional N q p t)≤Real.exp (budgetScore c t)/(K:ℝ):=by
  have h:=budget_pair_le (conditional_tilt_budget hq hp c p t) (swapK_bounded K)
  have e:pairing (phi K) (conditional N q p t)=(1/(K:ℝ))*pairing (swapK K) (pt (conditional N q p t)):=by
    calc
      _=pairing (pt (phi K)) (pt (conditional N q p t)):=by rw[pairing_pt,pt_pt]
      _=_:=by rw[pt_phi,←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_div,pairing_smul_left]
  rw[e]
  simpa[div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_left h (div_nonneg zero_le_one (Nat.cast_nonneg K))

/-- Change the actual trace-preserving flag-output probability vector.
This is a comparison physical channel, not a postselection assumption.
The exact coherent counter law below gives moment normalization even
for fully adaptive interleavings with arbitrary quantum memories. -/
def normalizer (q w:Coeff m):ℝ:=∑i:Fin m,q i*Real.exp (w i)
def qReweight (q w:Coeff m):Coeff m:=fun i=>q i*Real.exp (w i)/normalizer q w

theorem normalizer_pos{q:Coeff m}(hp:∀i,0<q i) (hm:0<m) (w:Coeff m):0<normalizer q w:=by
  unfold normalizer
  apply sum_pos (fun i _=>mul_pos (hp i) (Real.exp_pos _))
  exact ⟨⟨0,hm⟩,mem_univ _⟩

theorem qReweight_positive{q:Coeff m}(hp:∀i,0<q i) (hm:0<m) (w:Coeff m) (i:Fin m):0<qReweight q w i:=
  div_pos (mul_pos (hp i) (Real.exp_pos _)) (normalizer_pos hp hm w)

theorem qReweight_probability{q:Coeff m}(hp:∀i,0<q i) (hm:0<m) (w:Coeff m):
    probability (qReweight q w):=by
  refine ⟨fun i=>(qReweight_positive hp hm w i).le,?_⟩
  unfold qReweight;rw[←sum_div]
  exact div_self (normalizer_pos hp hm w).ne'

theorem reweight_flag_eq{q:Coeff m}(hp:∀i,0<q i) (hm:0<m) (w:Coeff m) (i:Fin m):
    flagAmplitude q i*Real.exp ((w i-Real.log (normalizer q w))/2)=flagAmplitude (qReweight q w) i:=by
  unfold flagAmplitude
  rw[Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,Real.rpow_def_of_pos (hp i),
    Real.rpow_def_of_pos (qReweight_positive hp hm w i),←Real.exp_add]
  unfold qReweight
  rw[Real.log_div (mul_ne_zero (hp i).ne' (Real.exp_pos _).ne') (normalizer_pos hp hm w).ne',
    Real.log_mul (hp i).ne' (Real.exp_pos _).ne',Real.log_exp]
  congr 1;ring

theorem mass_reweight{q:Coeff m}(hp:∀i,0<q i) (hm:0<m) (w:Coeff m)
    (p:Protocol m A B N) (t:CT m N):
    mass N (qReweight q w) p t=
      Real.exp (countExp w t.2-(total t.2:ℝ)*Real.log (normalizer q w))*mass N q p t:=by
  let g:Coeff m:=fun _=>Real.exp (0/2)
  let f:Coeff m:=fun i=>Real.exp ((w i-Real.log (normalizer q w))/2)
  have ha:(fun i=>flagAmplitude q i*f i)=flagAmplitude (qReweight q w):=funext (reweight_flag_eq hp hm w)
  have hb:(fun i=>labelAmplitude m i*g i)=labelAmplitude m:=by funext i;simp[g]
  have hrec:=recordRun_scale (N:=N) (flagAmplitude q) (labelAmplitude m) g f p (le_refl N)
  rw[ha,hb] at hrec
  unfold mass conditional actual
  rw[hrec,getCnt_scale,trR_smul]
  unfold g f
  rw[pairWeight_exp]
  congr 2
  unfold pairExp
  rw[countExp_const,countExp_sub,countExp_const]
  ring

theorem moment_sum{q:Coeff m}(hp:∀i,0<q i) (hm:0<m) (w:Coeff m) (p:Protocol m A B N):
    ∑t:CT m N,Real.exp (countExp w t.2-(total t.2:ℝ)*Real.log (normalizer q w))*mass N q p t=1:=by
  simp_rw[←mass_reweight hp hm w p]
  exact mass_sum (qReweight_probability hp hm w) p

def oneTilt (i:Fin m) (h:ℝ):Coeff m:=fun j=>if j=i then h else 0

theorem oneTilt_countExp (i:Fin m) (h:ℝ) (k:Count m N):
    countExp (oneTilt i h) k=((k i).val:ℝ)*h:=by
  unfold countExp oneTilt
  simp only[mul_ite,mul_zero]
  simp

theorem oneTilt_normalizer{q:Coeff m}(hq:probability q) (i:Fin m) (h:ℝ):
    normalizer q (oneTilt i h)=1+q i*(Real.exp h-1):=by
  unfold normalizer
  have e (j:Fin m):q j*Real.exp (oneTilt i h j)=q j+(if j=i then q j*(Real.exp h-1) else 0):=by
    by_cases hj:j=i <;> simp[oneTilt,hj] <;> ring
  simp_rw[e]
  rw[sum_add_distrib,hq.2]
  simp

theorem log_normalizer_bound{q:Coeff m}(hq:probability q) (hp:∀i,0<q i) (hm:0<m)
    (i:Fin m){h:ℝ}(hh:|h|≤1):
    Real.log (normalizer q (oneTilt i h))≤q i*h+h^2:=by
  have h2:Real.exp h-1-h≤h^2:=(le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hh)
  have hq1:q i≤1:=by rw[←hq.2];exact single_le_sum (fun j _=>hq.1 j) (mem_univ i)
  have hp1:=mul_le_mul_of_nonneg_left h2 (hq.1 i)
  have hp2:=mul_le_mul_of_nonneg_right hq1 (sq_nonneg h)
  calc
    _≤normalizer q (oneTilt i h)-1:=Real.log_le_sub_one_of_pos (normalizer_pos hp hm (oneTilt i h))
    _=q i*(Real.exp h-1):=by rw[oneTilt_normalizer hq];ring
    _≤_:=by linarith

def deviation (q:Coeff m) (t:CT m N) (i:Fin m):ℝ:=
    ((t.2 i).val:ℝ)-q i*(total t.2:ℝ)
def typical (q:Coeff m) (δ:ℝ) (t:CT m N):Prop:=∀i:Fin m,|deviation q t i|≤δ*(N:ℝ)
instance typicalDecidable (q:Coeff m) (δ:ℝ) (t:CT m N):Decidable (typical q δ t):=Classical.propDecidable _

theorem total_l_le{t:CT m N}(ht:pairTotal t=N):total t.2≤N:=by unfold pairTotal at ht;omega

theorem bad_tail_mass{q:Coeff m}(hq:probability q) (hp:∀i,0<q i) (hm:0<m)
    (p:Protocol m A B N) (i:Fin m) (δ h e:ℝ) (hh:0<h) (h1:h≤1) (hsmall:h≤δ/2) (he:e=1∨e= -1):
    ∑t∈univ.filter (fun t:CT m N=>δ*(N:ℝ)<e*deviation q t i),mass N q p t
      ≤ Real.exp (-h*δ*(N:ℝ)/2):=by
  classical
  let w:=oneTilt i (e*h)
  let expo (t:CT m N):ℝ:=countExp w t.2-(total t.2:ℝ)*Real.log (normalizer q w)
  have e2:e^2=1:=by rcases he with h|h <;> rw[h] <;> norm_num
  have eabs:|e*h|≤1:=by rcases he with he'|he' <;> rw[he'] <;> simpa[abs_of_nonneg hh.le] using h1
  have hZ:=log_normalizer_bound hq hp hm i eabs
  rw[show (e*h)^2=h^2 by rw[mul_pow,e2,one_mul]] at hZ
  have hexpo (t:CT m N) (ht:δ*(N:ℝ)<e*deviation q t i) (hs:pairTotal t=N):
      h*δ*(N:ℝ)/2≤expo t:=by
    unfold expo w
    rw[oneTilt_countExp]
    have hl:0≤(total t.2:ℝ):=Nat.cast_nonneg _
    have hlN:(total t.2:ℝ)≤N:=by exact_mod_cast total_l_le hs
    have hmul:=mul_le_mul_of_nonneg_left hZ hl
    have hdev:=mul_le_mul_of_nonneg_left ht.le hh.le
    have hsq:=mul_le_mul_of_nonneg_right hsmall hh.le
    have ht2:=mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg N)
    have ht3:=mul_le_mul_of_nonneg_right hlN (sq_nonneg h)
    unfold deviation at hdev
    nlinarith only[hmul,hdev,ht2,ht3]
  let S:Finset (CT m N):=univ.filter (fun t=>δ*(N:ℝ)<e*deviation q t i)
  have hterm (t:CT m N) (ht:t∈S):
      Real.exp (h*δ*(N:ℝ)/2)*mass N q p t≤Real.exp (expo t)*mass N q p t:=by
    by_cases hs:pairTotal t=N
    · apply mul_le_mul_of_nonneg_right _ (mass_nonneg hq p t)
      apply Real.exp_le_exp.mpr
      exact hexpo t (mem_filter.mp ht).2 hs
    · unfold mass;rw[conditional_zero p (le_refl N) t hs,trR_zero,mul_zero,mul_zero]
  have hsum:=sum_le_sum hterm
  rw[←mul_sum] at hsum
  have hfull:(∑t∈S,Real.exp (expo t)*mass N q p t)≤1:=by
    calc
      _≤∑t:CT m N,Real.exp (expo t)*mass N q p t:=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun t _ _=>mul_nonneg (Real.exp_pos _).le (mass_nonneg hq p t))
      _=1:=moment_sum hp hm w p
  have hbound:=hsum.trans hfull
  have hpos:=Real.exp_pos (h*δ*(N:ℝ)/2)
  apply (le_of_mul_le_mul_left ?_ hpos)
  calc
    Real.exp (h*δ*(N:ℝ)/2)*(∑t∈S,mass N q p t)≤1:=hbound
    _=Real.exp (h*δ*(N:ℝ)/2)*Real.exp (-h*δ*(N:ℝ)/2):=by rw[←Real.exp_add];ring_nf;rw[Real.exp_zero]

/-- Union bound over all 2m one-sided deviations, valid for the
coherent count distribution of any adaptive physical protocol. -/
theorem atypical_mass{q:Coeff m}(hq:probability q) (hp:∀i,0<q i) (hm:0<m)
    (p:Protocol m A B N){δ:ℝ}(hδ:0<δ):
    let h:=min (δ/2) (1/2)
    ∑t∈univ.filter (fun t:CT m N=>¬typical q δ t),mass N q p t
      ≤ (2*(m:ℝ))*Real.exp (-h*δ*(N:ℝ)/2):=by
  classical
  let h:=min (δ/2) (1/2)
  have hh:0<h:=lt_min (by linarith) (by norm_num)
  have h1:h≤1:=(min_le_right _ _).trans (by norm_num)
  have hsmall:h≤δ/2:=min_le_left _ _
  let H (i:Fin m) (t:CT m N):ℝ:=
    (if δ*(N:ℝ)<deviation q t i then mass N q p t else 0)+
    (if δ*(N:ℝ)< -deviation q t i then mass N q p t else 0)
  have hnon (i:Fin m) (t:CT m N):0≤H i t:=by unfold H;split_ifs <;> linarith[mass_nonneg hq p t]
  have hterm (t:CT m N):(if ¬typical q δ t then mass N q p t else 0)≤∑i:Fin m,H i t:=by
    by_cases ht:typical q δ t
    · simp[ht];exact sum_nonneg fun i _=>hnon i t
    · obtain ⟨i,hi⟩:=not_forall.mp ht
      have hi':δ*(N:ℝ)<deviation q t i∨δ*(N:ℝ)< -deviation q t i:=by
        by_contra! h';apply hi;rw[abs_le];constructor<;>linarith
      simp only[ht,not_false_eq_true,ite_true]
      apply le_trans ?_ (single_le_sum (fun j _=>hnon j t) (mem_univ i))
      unfold H
      rcases hi' with h'|h' <;> simp only[h',ite_true] <;> split_ifs <;> linarith[mass_nonneg hq p t]
  have hs:=sum_le_sum (fun t (_:t∈(univ:Finset (CT m N)))=>hterm t)
  rw[←sum_filter,Finset.sum_comm] at hs
  apply hs.trans
  calc
    _≤∑i:Fin m,2*Real.exp (-h*δ*(N:ℝ)/2):=by
      apply sum_le_sum
      intro i _
      unfold H
      rw[sum_add_distrib,←sum_filter,←sum_filter]
      have hpos:=bad_tail_mass hq hp hm p i δ h 1 hh h1 hsmall (Or.inl rfl)
      have hneg:=bad_tail_mass hq hp hm p i δ h (-1) hh h1 hsmall (Or.inr rfl)
      simp only[one_mul,neg_one_mul] at hpos hneg
      linarith
    _=_:=by unfold h;simp;ring

theorem typical_score{q:Coeff m}(hq:probability q) (hp:∀i,0<q i) (c:RateRoot q)
    {δ:ℝ}{t:CT m N}(ht:typical q δ t) (hs:pairTotal t=N):
    budgetScore c t≤(N:ℝ)*(c.rate+δ*∑i:Fin m,c.logWeight i):=by
  have hA:countExp (fun i=>Real.log (1+c.z i)) t.1≤(total t.1:ℝ)*c.rate:=by
    rw[←countExp_const]
    exact sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (c.log_z_le_rate i hp) (Nat.cast_nonneg _)
  have hB:countExp c.logWeight t.2≤(total t.2:ℝ)*c.rate+δ*(N:ℝ)*(∑i:Fin m,c.logWeight i):=by
    unfold countExp
    have h (i:Fin m):((t.2 i).val:ℝ)≤q i*(total t.2:ℝ)+δ*(N:ℝ):=by
      have h':= (abs_le.mp (ht i)).2;unfold deviation at h';linarith
    calc
      _≤∑i:Fin m,(q i*(total t.2:ℝ)+δ*(N:ℝ))*c.logWeight i:=
        sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (h i) (c.logWeight_nonneg hp i)
      _=_:=by
        simp_rw[add_mul];rw[sum_add_distrib,←mul_sum]
        have he:∑i:Fin m,q i*(total t.2:ℝ)*c.logWeight i=(total t.2:ℝ)*∑i:Fin m,q i*c.logWeight i:=by
          rw[mul_sum];exact sum_congr rfl fun i _=>by ring
        rw[he,c.sum_logWeight]
  have htot:(total t.1:ℝ)+(total t.2:ℝ)=N:=by exact_mod_cast hs
  unfold budgetScore
  nlinarith only[hA,hB,(show ((total t.1:ℝ)+(total t.2:ℝ))*c.rate=(N:ℝ)*c.rate by rw[htot])]

def counterDimension (m N:ℕ):ℕ:=(N+1)^(2*m)
theorem counterDimension_eq (m N:ℕ):Fintype.card (CT m N)=counterDimension m N:=by
  simp only[CT,Count,counterDimension,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  rw[←pow_add]
  congr 1
  omega

/-- Finite-block strong converse bound against arbitrary actual adaptive
completely PPT-preserving maps. The polynomial prefactor is intrinsic
only to this proof by coherent counters; we don't assert finite block
optimality away from a uniform profile. -/
theorem profile_fidelity_upper{q:Coeff m}(hq:probability q) (hp:∀i,0<q i) (hm:0<m)
    (c:RateRoot q){K:ℕ}(hK:0<K) (p:Protocol m (finWire K) (finWire K) N)
    {η:ℝ}(hη:0<η) (hRate:Real.exp ((N:ℝ)*(c.rate+η))≤K):
    let δ:=η/(2*(1+∑i:Fin m,c.logWeight i))
    let h:=min (δ/2) (1/2)
    pairing (phi K) (run (actual q) p)≤
       (counterDimension m N:ℝ)^2*Real.exp (-(N:ℝ)*η/2)+
       2*(m:ℝ)*(counterDimension m N:ℝ)*Real.exp (-h*δ*(N:ℝ)/2):=by
  classical
  let δ:=η/(2*(1+∑i:Fin m,c.logWeight i))
  let h:=min (δ/2) (1/2)
  have hc:0≤∑i:Fin m,c.logWeight i:=sum_nonneg fun i _=>c.logWeight_nonneg hp i
  have hδ:0<δ:=div_pos hη (by linarith)
  have hprod:δ*(∑i:Fin m,c.logWeight i)≤η/2:=by
    have he:δ*(2*(1+∑i:Fin m,c.logWeight i))=η:=div_mul_cancel₀ _ (by linarith)
    nlinarith
  have htyp (t:CT m N) (ht:typical q δ t):
      pairing (phi K) (conditional N q p t)≤Real.exp (-(N:ℝ)*η/2):=by
    by_cases hs:pairTotal t=N
    · apply (conditional_overlap_budget hq hp c hK p t).trans
      have h1:=typical_score hq hp c ht hs
      apply (div_le_iff₀ (Nat.cast_pos.mpr hK)).2
      calc
        _≤Real.exp ((N:ℝ)*(c.rate+η/2)):=Real.exp_le_exp.mpr (h1.trans (by gcongr))
        _=Real.exp (-(N:ℝ)*η/2)*Real.exp ((N:ℝ)*(c.rate+η)):=by rw[←Real.exp_add];congr 1;ring
        _≤_:=mul_le_mul_of_nonneg_left hRate (Real.exp_pos _).le
    · rw[conditional_zero p (le_refl N) t hs]
      simp[pairing,Real.exp_nonneg]
  have hterm (t:CT m N):pairing (phi K) (conditional N q p t)≤
      Real.exp (-(N:ℝ)*η/2)+(if ¬typical q δ t then mass N q p t else 0):=by
    by_cases ht:typical q δ t
    · simpa[ht,neg_mul] using htyp t ht
    · simp[ht]
      have h0:=Real.exp_pos (-((N:ℝ)*η)/2)
      linarith[conditional_overlap_mass hq hK p t]
  have hs:=sum_le_sum (fun t (_:t∈(univ:Finset (CT m N)))=>hterm t)
  rw[sum_add_distrib,←sum_filter,sum_const,card_univ,nsmul_eq_mul,counterDimension_eq] at hs
  have hup:=postselect_overlap_bound (N:=N) hq K p
  rw[counterDimension_eq] at hup
  apply hup.trans
  have hmass:=atypical_mass hq hp hm p hδ
  have hsum:=hs.trans (add_le_add le_rfl hmass)
  have hmul:=mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (counterDimension m N))
  unfold h δ at *
  convert hmul using 1 <;> ring

#print axioms conditional_tilt_budget
#print axioms moment_sum
#print axioms atypical_mass
#print axioms profile_fidelity_upper
end
end General
end PlatypusPPT
