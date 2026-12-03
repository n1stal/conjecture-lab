module
public import PhysicalTypeRows
public import GeneralConverse
import Mathlib.Analysis.Complex.Exponential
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

variable {m N:ℕ}

abbrev Coord (m:ℕ):Type:=Fin m×Bool
def localMark (c:Coord m) (p:Bip m):Prop:=if c.2 then p.1=some c.1 else p.2=some c.1
instance localMarkDecidable (c:Coord m) (p:Bip m):Decidable (localMark c p):=Classical.propDecidable _
def countCoord (t:CT m N) (c:Coord m):ℕ:=if c.2 then (t.1 c.1).val else (t.2 c.1).val
def markMass (q:Coeff m) (a:ℝ) (b:Coeff m) (c:Coord m):ℝ:=orientationProb q a b c.1 c.2
def baseProb (q:Coeff m) (a:ℝ) (b:Coeff m) (p:Bip m):ℝ:=(pairState q a b p p).re

theorem baseProb_nonneg{q:Coeff m}(hq:probability q){a:ℝ}{b:Coeff m}
    (ha:0≤a) (hb:∀i,0≤b i) (hs:a+∑i:Fin m,b i=1) (p:Bip m):0≤baseProb q a b p:=
  (Complex.nonneg_iff.mp (pairState_density hq ha hb hs).1.diag_nonneg).1

theorem baseProb_sum{q:Coeff m}(hq:probability q){a:ℝ}{b:Coeff m}
    (ha:0≤a) (hb:∀i,0≤b i) (hs:a+∑i:Fin m,b i=1):
    ∑p:Bip m,baseProb q a b p=1:=by
  unfold baseProb
  rw[←Complex.re_sum,←show (pairState q a b).trace=∑p:Bip m,pairState q a b p p by rfl,
    (pairState_density hq ha hb hs).2,Complex.one_re]

theorem baseProb_mark{q:Coeff m}(hq:probability q){a:ℝ}{b:Coeff m}
    (ha:0≤a) (hb:∀i,0≤b i) (hs:a+∑i:Fin m,b i=1) (c:Coord m):
    ∑p∈(univ:Finset (Bip m)).filter (localMark c),baseProb q a b p=markMass q a b c:=by
  classical
  have hsingle:crossLabel c.1 c.2∈(univ:Finset (Bip m)).filter (localMark c):=by
    cases c with | mk i u =>cases u <;> simp[localMark,crossLabel]
  have hzero (p:Bip m) (hp:p∈(univ:Finset (Bip m)).filter (localMark c)) (he:p≠crossLabel c.1 c.2):
      baseProb q a b p=0:=by
    by_cases hx:∃i u,p=crossLabel i u
    · obtain ⟨i,u,rfl⟩:=hx
      have hm:localMark c (crossLabel i u):=(mem_filter.mp hp).2
      obtain ⟨j,v⟩:=c
      cases u <;> cases v <;> simp[localMark,crossLabel] at hm <;> subst_vars <;> exact (he rfl).elim
    · unfold baseProb
      rw[pairState_nonCross q a b p p hx,Complex.zero_re]
  rw[sum_eq_single (crossLabel c.1 c.2)]
  · unfold baseProb markMass
    have hn:0≤orientationProb q a b c.1 c.2:=by
      rcases c with ⟨i,u⟩
      cases u
      · exact mul_nonneg ha (hq.1 i)
      · exact hb i
    rw[pairState_cross,ite_eq_left rfl,Complex.ofReal_re,←pow_two,Real.sq_sqrt hn]
  · exact fun p hp h=>hzero p hp h
  · exact fun h=>False.elim (h hsingle)

theorem coord_count_filter (t:WordPair m N) (c:Coord m):
    countCoord (wordType t) c=(univ.filter (fun j:Fin N=>localMark c (sitePair t j))).card:=by
  rcases c with ⟨i,u⟩
  cases u
  · change (univ.filter (fun j:Fin N=>t.2 j=some i)).card=_
    congr 1
    ext j
    simp[localMark,sitePair]
  · change (univ.filter (fun j:Fin N=>t.1 j=some i)).card=_
    congr 1
    ext j
    simp[localMark,sitePair]

theorem pairTensor_diag_prod{q:Coeff m}(hq:probability q){a:ℝ}{b:Coeff m}
    (ha:0≤a) (hb:∀i,0≤b i) (hs:a+∑i:Fin m,b i=1) (p:WordPair m N):
    (wordTensor (pairState q a b) N p p).re=∏j:Fin N,baseProb q a b (sitePair p j):=by
  have hD:=(pairState_density hq ha hb hs).1
  have he (z:Bip m):pairState q a b z z=(baseProb q a b z:ℂ):=by
    apply Complex.ext
    · simp[baseProb]
    · simpa only[Complex.ofReal_im] using (Complex.nonneg_iff.mp (hD.diag_nonneg (i:=z))).2.symm
  unfold wordTensor
  simp_rw[he]
  rw[←Complex.ofReal_prod,Complex.ofReal_re]

def wordPairEquiv (m N:ℕ):WordPair m N≃(Fin N→Bip m) where
  toFun p j:=sitePair p j
  invFun f:=(fun j=>(f j).1,fun j=>(f j).2)
  left_inv:=by intro p;cases p;rfl
  right_inv:=by
    intro f
    funext j
    change ((f j).1,(f j).2)=f j
    exact Prod.eta _

theorem count_exponential_product (c:Coord m) (h:ℝ) (p:WordPair m N):
    Real.exp (h*(countCoord (wordType p) c:ℝ))=
      ∏j:Fin N,Real.exp (if localMark c (sitePair p j) then h else 0):=by
  rw[coord_count_filter,←Real.exp_sum]
  congr 1
  rw[←sum_filter,sum_const,nsmul_eq_mul]
  ring

theorem iid_normalizer{q:Coeff m}(hq:probability q){a:ℝ}{b:Coeff m}
    (ha:0≤a) (hb:∀i,0≤b i) (hs:a+∑i:Fin m,b i=1) (c:Coord m) (h:ℝ):
    ∑p:Bip m,Real.exp (if localMark c p then h else 0)*baseProb q a b p=
      1+markMass q a b c*(Real.exp h-1):=by
  have ht (p:Bip m):Real.exp (if localMark c p then h else 0)*baseProb q a b p=
      baseProb q a b p+(if localMark c p then (Real.exp h-1)*baseProb q a b p else 0):=by
    by_cases he:localMark c p <;> simp[he] <;> ring
  simp_rw[ht]
  rw[sum_add_distrib,baseProb_sum hq ha hb hs,←sum_filter,←mul_sum,baseProb_mark hq ha hb hs]
  ring

theorem iid_moment{q:Coeff m}(hq:probability q){a:ℝ}{b:Coeff m}
    (ha:0≤a) (hb:∀i,0≤b i) (hs:a+∑i:Fin m,b i=1) (c:Coord m) (h:ℝ):
    ∑t:CT m N,Real.exp (h*(countCoord t c:ℝ))*typeMass t (wordTensor (pairState q a b) N)=
      (1+markMass q a b c*(Real.exp h-1))^N:=by
  classical
  let X:=wordTensor (pairState q a b) N
  simp_rw[typeMass_diag,sum_filter,mul_sum]
  rw[sum_comm]
  have ht (p:WordPair m N):∑t:CT m N,Real.exp (h*(countCoord t c:ℝ))*
      (if wordType p=t then (X p p).re else 0)=Real.exp (h*(countCoord (wordType p) c:ℝ))*(X p p).re:=by
    simp[mul_ite]
  calc
    _=∑p:WordPair m N,Real.exp (h*(countCoord (wordType p) c:ℝ))*(X p p).re:=
      sum_congr rfl fun p _=>ht p
    _=∑p:WordPair m N,∏j:Fin N,Real.exp (if localMark c (sitePair p j) then h else 0)*baseProb q a b (sitePair p j):=by
      apply sum_congr rfl
      intro p _
      unfold X
      rw[count_exponential_product,pairTensor_diag_prod hq ha hb hs,←prod_mul_distrib]
    _=∑w:Fin N→Bip m,∏j:Fin N,Real.exp (if localMark c (w j) then h else 0)*baseProb q a b (w j):=
      Fintype.sum_equiv (wordPairEquiv m N) _ _ (fun p=>rfl)
    _=(∑z:Bip m,Real.exp (if localMark c z then h else 0)*baseProb q a b z)^N:=
      (Fintype.sum_pow (fun z:Bip m=>Real.exp (if localMark c z then h else 0)*baseProb q a b z) N).symm
    _=_:=by rw[iid_normalizer hq ha hb hs]

theorem markMass_bounds{q:Coeff m}(hq:probability q){a:ℝ}{b:Coeff m}
    (ha:0≤a) (hb:∀i,0≤b i) (hs:a+∑i:Fin m,b i=1) (c:Coord m):
    0≤markMass q a b c∧markMass q a b c≤1:=by
  rw[←baseProb_mark hq ha hb hs]
  refine ⟨sum_nonneg (fun p _=>baseProb_nonneg hq ha hb hs p),?_⟩
  rw[←baseProb_sum hq ha hb hs]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _=>baseProb_nonneg hq ha hb hs p)

theorem iid_Z_pos{p h:ℝ}(hp:0≤p) (h1:p≤1):0<1+p*(Real.exp h-1):=by
  by_cases h0:p=0
  · simp[h0]
  · have hp':0<p:=lt_of_le_of_ne hp (Ne.symm h0)
    have hpos:=mul_pos hp' (Real.exp_pos h)
    nlinarith only[hpos,h1]

theorem iid_log_Z{p h:ℝ}(hp:0≤p) (h1:p≤1) (hh:|h|≤1):
    Real.log (1+p*(Real.exp h-1))≤p*h+h^2:=by
  have hpos:=iid_Z_pos (h:=h) hp h1
  have hZ:=Real.log_le_sub_one_of_pos hpos
  have he:Real.exp h-1-h≤h^2:=(le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hh)
  have hw:=mul_le_mul_of_nonneg_left he hp
  have hh':=mul_le_mul_of_nonneg_right h1 (sq_nonneg h)
  linarith

def iidDeviation (q:Coeff m) (a:ℝ) (b:Coeff m) (t:CT m N) (c:Coord m):ℝ:=
    (countCoord t c:ℝ)-(N:ℝ)*markMass q a b c

def iidNear (q:Coeff m) (a:ℝ) (b:Coeff m) (δ:ℝ) (t:CT m N):Prop:=
    ∀c:Coord m,|iidDeviation q a b t c|≤δ*(N:ℝ)
instance iidNearDecidable (q:Coeff m) (a:ℝ) (b:Coeff m) (δ:ℝ) (t:CT m N):Decidable (iidNear q a b δ t):=Classical.propDecidable _

theorem iid_centered_moment{q:Coeff m}(hq:probability q){a:ℝ}{b:Coeff m}
    (ha:0≤a) (hb:∀i,0≤b i) (hs:a+∑i:Fin m,b i=1) (c:Coord m) (h:ℝ) (hh:|h|≤1):
    ∑t:CT m N,Real.exp (h*iidDeviation q a b t c)*typeMass t (wordTensor (pairState q a b) N)≤Real.exp ((N:ℝ)*h^2):=by
  let p:=markMass q a b c
  obtain ⟨hp,h1⟩:=markMass_bounds hq ha hb hs c
  unfold iidDeviation
  simp_rw[mul_sub,Real.exp_sub,div_mul_eq_mul_div,←Finset.sum_div]
  rw[iid_moment hq ha hb hs]
  have hZ:=iid_Z_pos (h:=h) hp h1
  rw[←Real.exp_log hZ,←Real.exp_nat_mul,←Real.exp_sub]
  apply Real.exp_le_exp.mpr
  have hhZ:=mul_le_mul_of_nonneg_left (iid_log_Z hp h1 hh) (Nat.cast_nonneg N)
  nlinarith only[hhZ]

theorem iid_bad_tail{q:Coeff m}(hq:probability q){a:ℝ}{b:Coeff m}
    (ha:0≤a) (hb:∀i,0≤b i) (hs:a+∑i:Fin m,b i=1)
    (c:Coord m) (δ h e:ℝ) (hh:0<h) (h1:h≤1) (hsmall:h≤δ/2) (he:e=1∨e=-1):
    ∑t∈univ.filter (fun t:CT m N=>δ*(N:ℝ)<e*iidDeviation q a b t c),
      typeMass t (wordTensor (pairState q a b) N)≤Real.exp (-h*δ*(N:ℝ)/2):=by
  classical
  let X:=wordTensor (pairState q a b) N
  let S:Finset (CT m N):=univ.filter (fun t=>δ*(N:ℝ)<e*iidDeviation q a b t c)
  have hX: X.PosSemidef:=(wordTensor_psd (pairState_density hq ha hb hs).1 N)
  have e2:e^2=1:=by rcases he with h|h <;> rw[h] <;> norm_num
  have eabs:|e*h|≤1:=by rcases he with he'|he' <;> rw[he'] <;> simpa[abs_of_nonneg hh.le] using h1
  have hterm (t:CT m N) (ht:t∈S):Real.exp (h*δ*(N:ℝ))*typeMass t X≤
      Real.exp ((e*h)*iidDeviation q a b t c)*typeMass t X:=by
    apply mul_le_mul_of_nonneg_right _ (typeMass_nonneg t hX)
    apply Real.exp_le_exp.mpr
    have hdev:=mul_le_mul_of_nonneg_left (mem_filter.mp ht).2.le hh.le
    nlinarith only[hdev]
  have ht:=sum_le_sum hterm
  rw[←mul_sum] at ht
  have hm:=iid_centered_moment (N:=N) hq ha hb hs c (e*h) eabs
  rw[mul_pow,e2,one_mul] at hm
  have hfull:Real.exp (h*δ*(N:ℝ))*(∑t∈S,typeMass t X)≤Real.exp ((N:ℝ)*h^2):=
    ht.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun t _ _=>mul_nonneg (Real.exp_pos _).le (typeMass_nonneg t hX))).trans hm)
  apply le_of_mul_le_mul_left _ (Real.exp_pos (h*δ*(N:ℝ)))
  apply hfull.trans
  rw[←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hh' :=mul_le_mul_of_nonneg_right hsmall hh.le
  have hN:=mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg N)
  nlinarith only[hN]

/-- Simultaneous concentration of the two local label frequency
vectors under the actual iid output density. -/
theorem iid_atypical_mass{q:Coeff m}(hq:probability q){a:ℝ}{b:Coeff m}
    (ha:0≤a) (hb:∀i,0≤b i) (hs:a+∑i:Fin m,b i=1){δ:ℝ}(hδ:0<δ):
    let h:=min (δ/2) (1/2)
    ∑t∈univ.filter (fun t:CT m N=>¬iidNear q a b δ t),typeMass t (wordTensor (pairState q a b) N)
      ≤4*(m:ℝ)*Real.exp (-h*δ*(N:ℝ)/2):=by
  classical
  let X:=wordTensor (pairState q a b) N
  let h:=min (δ/2) (1/2)
  let H (c:Coord m) (t:CT m N):ℝ:=
    (if δ*(N:ℝ)< iidDeviation q a b t c then typeMass t X else 0)+
    (if δ*(N:ℝ)< -iidDeviation q a b t c then typeMass t X else 0)
  have hX:X.PosSemidef:=wordTensor_psd (pairState_density hq ha hb hs).1 N
  have hh:0<h:=lt_min (by linarith) (by norm_num)
  have h1:h≤1:=(min_le_right _ _).trans (by norm_num)
  have hsmall:h≤δ/2:=min_le_left _ _
  have hnon (c:Coord m) (t:CT m N):0≤H c t:=by unfold H;split_ifs <;> linarith[typeMass_nonneg t hX]
  have hterm (t:CT m N):(if ¬iidNear q a b δ t then typeMass t X else 0)≤∑c:Coord m,H c t:=by
    by_cases ht:iidNear q a b δ t
    · simp[ht];exact sum_nonneg fun c _=>hnon c t
    · obtain ⟨c,hc⟩:=not_forall.mp ht
      have hc':δ*(N:ℝ)< iidDeviation q a b t c∨δ*(N:ℝ)< -iidDeviation q a b t c:=by
        by_contra! h';apply hc;rw[abs_le];constructor<;>linarith
      simp only[ht,not_false_eq_true,ite_true]
      apply le_trans ?_ (single_le_sum (fun j _=>hnon j t) (mem_univ c))
      unfold H
      rcases hc' with h'|h' <;> simp only[h',ite_true] <;> split_ifs <;> linarith[typeMass_nonneg t hX]
  have hsum:=sum_le_sum (fun t (_:t∈(univ:Finset (CT m N)))=>hterm t)
  rw[←sum_filter,sum_comm] at hsum
  apply hsum.trans
  calc
    _≤∑c:Coord m,2*Real.exp (-h*δ*(N:ℝ)/2):=by
      apply sum_le_sum
      intro c _
      unfold H
      rw[sum_add_distrib,←sum_filter,←sum_filter]
      have hpos:=iid_bad_tail (N:=N) hq ha hb hs c δ h 1 hh h1 hsmall (Or.inl rfl)
      have hneg:=iid_bad_tail (N:=N) hq ha hb hs c δ h (-1) hh h1 hsmall (Or.inr rfl)
      simp only[one_mul,neg_one_mul] at hpos hneg
      linarith
    _=_:=by unfold h;simp[Coord] <;> ring

#print axioms iid_moment
#print axioms iid_centered_moment
#print axioms iid_atypical_mass
end
end General
end PlatypusPPT
