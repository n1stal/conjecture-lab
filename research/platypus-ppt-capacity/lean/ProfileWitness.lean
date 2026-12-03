module
public import ProfileEntropy
import Mathlib.Tactic.FieldSimp
@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Kronecker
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

variable {m:ℕ}

def weightedDiag (y:Coeff m):Bip m→ℂ:=∑i:Fin m,(y i:ℂ) • diagKet m i

theorem weightedDiag_inner (y:Coeff m):
    inner (weightedDiag y) (weightedDiag y)=((∑i:Fin m,y i*y i:ℝ):ℂ):=by
  unfold weightedDiag
  rw[inner_sum_l]
  simp only[inner_smul_l,inner_sum_r,inner_smul_r,Complex.conj_ofReal,diagKet,inner_evec,Prod.mk.injEq,Option.some.injEq,and_self,
    mul_ite,mul_zero,mul_one,←Complex.ofReal_mul,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw[Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp[hji,Ne.symm hji]
  · simp

theorem weightedDiag_norm (y:Coeff m)(hy:∑i:Fin m,y i*y i=1):
    inner (weightedDiag y) (weightedDiag y)=1:=by rw[weightedDiag_inner,hy,Complex.ofReal_one]

theorem ff_weighted_zero (y:Coeff m):inner (ffKet m) (weightedDiag y)=0:=by
  simp[weightedDiag,inner_sum_r,ffKet,diagKet,evec]
theorem weighted_ff_zero (y:Coeff m):inner (weightedDiag y) (ffKet m)=0:=by
  simp[weightedDiag,inner_sum_l,ffKet,diagKet,evec]
theorem first_weighted_zero (y:Coeff m) (i:Fin m):inner (firstKet m i) (weightedDiag y)=0:=by
  simp[weightedDiag,inner_sum_r,firstKet,diagKet,evec]
theorem second_weighted_zero (y:Coeff m) (i:Fin m):inner (secondKet m i) (weightedDiag y)=0:=by
  simp[weightedDiag,inner_sum_r,secondKet,diagKet,evec]
theorem weighted_first_zero (y:Coeff m) (i:Fin m):inner (weightedDiag y) (firstKet m i)=0:=by
  simp[weightedDiag,inner_sum_l,firstKet,diagKet,evec]
theorem weighted_second_zero (y:Coeff m) (i:Fin m):inner (weightedDiag y) (secondKet m i)=0:=by
  simp[weightedDiag,inner_sum_l,secondKet,diagKet,evec]

def profileInput (a:ℝ) (b:Coeff m):Bip m→ℂ:=
    (Real.sqrt a:ℂ) • ffKet m+weightedDiag (fun i=>Real.sqrt (b i))

def pairKet (q:Coeff m) (a:ℝ) (b:Coeff m) (i:Fin m):Bip m→ℂ:=
    (Real.sqrt (a*q i):ℂ) • firstKet m i+(Real.sqrt (b i):ℂ) • secondKet m i

def pairState (q:Coeff m) (a:ℝ) (b:Coeff m):Op (Bip m):=∑i:Fin m,ketProj (pairKet q a b i)

theorem profileInput_ff (a:ℝ) (b:Coeff m):profileInput a b (none,none)=(Real.sqrt a:ℂ):=by
  simp[profileInput,weightedDiag,ffKet,diagKet,evec]
theorem profileInput_fi (a:ℝ) (b:Coeff m) (i:Fin m):profileInput a b (none,some i)=0:=by
  simp[profileInput,weightedDiag,ffKet,diagKet,evec]
theorem profileInput_if (a:ℝ) (b:Coeff m) (i:Fin m):profileInput a b (some i,none)=0:=by
  simp[profileInput,weightedDiag,ffKet,diagKet,evec]
theorem profileInput_ij (a:ℝ) (b:Coeff m) (i j:Fin m):
    profileInput a b (some i,some j)=if i=j then (Real.sqrt (b i):ℂ) else 0:=by
  by_cases h:i=j
  · subst j;simp[profileInput,weightedDiag,ffKet,diagKet,evec]
  · simp[profileInput,weightedDiag,ffKet,diagKet,evec,h,show ∀k:Fin m,¬(i=k∧j=k) by intro k hk;exact h (hk.1.trans hk.2.symm)]

theorem profileInput_norm{a:ℝ}{b:Coeff m}(ha:0≤a) (hb:∀i,0≤b i) (hs:a+∑i:Fin m,b i=1):
    inner (profileInput a b) (profileInput a b)=1:=by
  unfold profileInput
  simp only[inner_add_l,inner_add_r,inner_smul_l,inner_smul_r,Complex.conj_ofReal,ff_norm,
    ff_weighted_zero,weighted_ff_zero,mul_zero,zero_mul,zero_add,add_zero,mul_one]
  have h:inner (weightedDiag (fun i=>Real.sqrt (b i))) (weightedDiag (fun i=>Real.sqrt (b i)))=
      ((∑i:Fin m,b i:ℝ):ℂ):=by
    rw[weightedDiag_inner]
    congr 1
    apply sum_congr rfl
    intro i _
    rw[←pow_two,Real.sq_sqrt (hb i)]
  rw[h,←Complex.ofReal_mul,←pow_two,Real.sq_sqrt ha,←Complex.ofReal_add,hs,Complex.ofReal_one]

theorem profileInput_density{a:ℝ}{b:Coeff m}(ha:0≤a) (hb:∀i,0≤b i) (hs:a+∑i:Fin m,b i=1):
    density (ketProj (profileInput a b)):=⟨ketProj_psd _,by rw[proj_outer,trace_outer,profileInput_norm ha hb hs]⟩

theorem wc_apply_profileInput{q:Coeff m}(hq:probability q){a:ℝ}(ha:0≤a) (b:Coeff m) (i:Fin m):
    applyKet (kraus (flagAmplitude q) (labelAmplitude m) i) (profileInput a b)=pairKet q a b i:=by
  ext ⟨r,s⟩
  unfold applyKet kraus
  simp only[Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,matrixUnit_apply,Fintype.sum_option]
  cases r <;> cases s
  all_goals
    simp[profileInput_ff,profileInput_fi,profileInput_if,profileInput_ij,flagAmplitude,labelAmplitude,
      pairKet,firstKet,secondKet,evec,ite_mul,mul_ite,Real.sqrt_mul ha (q i),mul_comm,mul_left_comm]
  all_goals
    split_ifs <;> simp_all

theorem physical_pair_output{q:Coeff m}(hq:probability q){a:ℝ}(ha:0≤a) (b:Coeff m):
    amp (actual q) (ketProj (profileInput a b))=pairState q a b:=by
  ext ⟨r,i⟩ ⟨s,j⟩
  rw[amp_apply]
  unfold actual wc pairState
  simp only[LinearMap.sum_apply,Matrix.sum_apply]
  apply sum_congr rfl
  intro k _
  rw[←wc_apply_profileInput hq ha b k,←amp_adMap_proj,amp_apply]

theorem pairState_density{q:Coeff m}(hq:probability q){a:ℝ}{b:Coeff m}(ha:0≤a) (hb:∀i,0≤b i) (hs:a+∑i:Fin m,b i=1):
    density (pairState q a b):=by
  rw[←physical_pair_output hq ha]
  have hin:=profileInput_density ha hb hs
  exact ⟨(actual_CP q).amp_psd hin.1,by rw[(actual_TP hq).amp,hin.2]⟩

/-- One-site positive, generally not normalized effect used before local
type compression. All basis vectors are the original physical qudits. -/
def typeWitness (y:Coeff m):Op (Bip m):=
    crossP m+∑i:Fin m,(y i:ℂ) • (outer (firstKet m i) (secondKet m i)+outer (secondKet m i) (firstKet m i))

theorem typeWitness_psd (y:Coeff m) (hy:∀i,0≤y i) (h1:∀i,y i≤1):
    (typeWitness y).PosSemidef:=by
  let H (i:Fin m):Op (Bip m):=(( (1+y i)/2:ℝ):ℂ) • ketProj (plusKet m i)+(((1-y i)/2:ℝ):ℂ) • ketProj (minusKet m i)
  have hH (i:Fin m):(H i).PosSemidef:=
    (psd_smul_real (ketProj_psd _) (by linarith[hy i])).add (psd_smul_real (ketProj_psd _) (by linarith[h1 i]))
  have he:typeWitness y=∑i:Fin m,H i:=by
    unfold typeWitness
    rw[crossP_expand,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ext u v
    simp only[H,plusKet,minusKet,proj_outer,outer_add_l,outer_add_r,outer_sub_l,outer_sub_r,Matrix.add_apply,
      Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_sub,
      Complex.ofReal_one,Complex.ofReal_ofNat]
    ring
  rw[he]
  exact Matrix.posSemidef_sum _ (fun i _=>hH i)

def typeSwap (y:Coeff m):Op (Bip m):=outer (ffKet m) (weightedDiag y)+outer (weightedDiag y) (ffKet m)

theorem pt_typeWitness (y:Coeff m):pt (typeWitness y)=crossP m+typeSwap y:=by
  unfold typeWitness typeSwap weightedDiag
  rw[pt_add,pt_crossP,pt_sum,outer_sum_l,outer_sum_r,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw[pt_smul,pt_add,outer_smul_l,outer_smul_r,Complex.conj_ofReal,←smul_add]
  simp[firstKet,secondKet,ffKet,diagKet,pt_matrixUnit,evec,add_comm]

theorem weighted_whole_complement (y:Coeff m) (hy:∑i:Fin m,y i*y i=1):
    (1-(crossP m+ketProj (ffKet m)+ketProj (weightedDiag y))).PosSemidef:=by
  apply projector_complement_psd
  · exact (((crossP_psd m).add (ketProj_psd _)).add (ketProj_psd _)).isHermitian
  · simp only[Matrix.add_mul,Matrix.mul_add,crossP_idem,
      crossP_orth_left m (ffKet m) (first_ff_zero m) (second_ff_zero m),
      crossP_orth_left m (weightedDiag y) (first_weighted_zero y) (second_weighted_zero y),
      crossP_orth_right m (ffKet m) (ff_first_zero m) (ff_second_zero m),
      crossP_orth_right m (weightedDiag y) (weighted_first_zero y) (weighted_second_zero y),
      proj_idem _ (ff_norm m),proj_idem _ (weightedDiag_norm y hy),proj_mul_proj,ff_weighted_zero,weighted_ff_zero,zero_smul,zero_add,add_zero]

theorem typeWitness_pt_bound (y:Coeff m) (hy:∑i:Fin m,y i*y i=1):bounded (pt (typeWitness y)) 1:=by
  rw[pt_typeWitness]
  have hminus:(1-(crossP m+typeSwap y)).PosSemidef:=by
    have h:=(weighted_whole_complement y hy).add (ketProj_psd (ffKet m-weightedDiag y))
    convert h using 1
    ext i j
    simp only[typeSwap,proj_outer,outer_sub_l,outer_sub_r,Matrix.add_apply,Matrix.sub_apply]
    ring
  have hplus:(1+(crossP m+typeSwap y)).PosSemidef:=by
    have h:=((weighted_whole_complement y hy).add ((crossP_psd m).add (crossP_psd m))).add (ketProj_psd (ffKet m+weightedDiag y))
    convert h using 1
    ext i j
    simp only[typeSwap,proj_outer,outer_add_l,outer_add_r,Matrix.add_apply,Matrix.sub_apply]
    ring
  exact ⟨by simpa using hminus,by simpa using hplus⟩

/-- Label-orientation parameterization of the cross basis. This is an
injective map into the actual bipartite space, not a replacement state. -/
def crossLabel (i:Fin m) (u:Bool):Bip m:=if u then (some i,none) else (none,some i)

theorem crossLabel_inj{i j:Fin m}{u v:Bool}(h:crossLabel i u=crossLabel j v):i=j∧u=v:=by
  cases u <;> cases v <;> simp[crossLabel] at h ⊢ <;> exact h

theorem typeWitness_cross (y:Coeff m) (i j:Fin m) (u v:Bool):
    typeWitness y (crossLabel i u) (crossLabel j v)=
      if i=j then (if u=v then 1 else (y i:ℂ)) else 0:=by
  rw[typeWitness,crossP_expand]
  cases u <;> cases v <;> by_cases h:i=j
  all_goals
    simp[crossLabel,firstKet,secondKet,evec,proj_outer,outer,Matrix.vecMulVec_apply,Matrix.sum_apply,h]
  all_goals
    subst_vars
    simp

theorem typeWitness_nonCross (y:Coeff m) (p q:Bip m) (hp:¬∃i u,p=crossLabel i u):
    typeWitness y p q=0:=by
  rw[typeWitness,crossP_expand]
  have h1 (i:Fin m):firstKet m i p=0:=by by_contra! h;apply hp;exact ⟨i,false,by simpa[firstKet,evec,crossLabel] using h⟩
  have h2 (i:Fin m):secondKet m i p=0:=by by_contra! h;apply hp;exact ⟨i,true,by simpa[secondKet,evec,crossLabel] using h⟩
  simp[Matrix.sum_apply,proj_outer,outer,Matrix.vecMulVec_apply,h1,h2]

def orientationProb (q:Coeff m) (a:ℝ) (b:Coeff m) (i:Fin m) (u:Bool):ℝ:=if u then b i else a*q i

theorem pairState_cross{q:Coeff m}{a:ℝ}{b:Coeff m}(i j:Fin m) (u v:Bool):
    pairState q a b (crossLabel i u) (crossLabel j v)=
      if i=j then ((Real.sqrt (orientationProb q a b i u)*Real.sqrt (orientationProb q a b i v):ℝ):ℂ) else 0:=by
  unfold pairState
  cases u <;> cases v <;> by_cases h:i=j
  all_goals
    simp[pairKet,firstKet,secondKet,evec,crossLabel,orientationProb,Matrix.sum_apply,ketProj,Matrix.vecMulVec_apply,h,
      ←Complex.ofReal_mul,ite_mul,mul_ite]
  all_goals
    subst_vars
    simp

theorem pairState_nonCross (q:Coeff m) (a:ℝ) (b:Coeff m) (p q':Bip m) (hp:¬∃i u,p=crossLabel i u):
    pairState q a b p q'=0:=by
  unfold pairState
  have h1 (i:Fin m):firstKet m i p=0:=by by_contra! h;apply hp;exact ⟨i,false,by simpa[firstKet,evec,crossLabel] using h⟩
  have h2 (i:Fin m):secondKet m i p=0:=by by_contra! h;apply hp;exact ⟨i,true,by simpa[secondKet,evec,crossLabel] using h⟩
  simp[Matrix.sum_apply,pairKet,ketProj,Matrix.vecMulVec_apply,h1,h2]

#print axioms physical_pair_output
#print axioms pairState_density
#print axioms typeWitness_psd
#print axioms typeWitness_pt_bound
#print axioms pairState_cross
end
end General
end PlatypusPPT
