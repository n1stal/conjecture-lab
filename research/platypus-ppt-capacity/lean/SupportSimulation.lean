module
public import LocalSimulation
public import ProfileCapacity
import Mathlib.Tactic.FieldSimp
@[expose] public section
open Matrix Finset Complex Filter
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Topology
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
set_option linter.style.haveILetI false
set_option maxRecDepth 4000
set_option maxHeartbeats 2400000

variable {I J:Type}[Fintype I][DecidableEq I][Fintype J][DecidableEq J]

/-- Basis isometry and physical local compression onto its range. The
discarded subspace is replaced by a chosen normalized input basis state. -/
def embedMap (e:I↪J):QMap I J:=adMap (basisEmbed e)
def rangeProj (e:I↪J):Op J:=basisEmbed e*(basisEmbed e)ᴴ
def extractMap (e:I↪J) (r:I):QMap J I:=
    adMap (basisEmbed e)ᴴ+measurePrepare (1-rangeProj e) (ketProj (evec r))

theorem basisEmbed_isometry (e:I↪J):
    (basisEmbed e)ᴴ*basisEmbed e=(1:Op I):=by
  ext i j
  simp[Matrix.mul_apply,Matrix.conjTranspose_apply,basisEmbed,Complex.star_def,
    Matrix.one_apply,mul_ite,ite_mul,e.injective.eq_iff,eq_comm]

theorem rangeProj_complement (e:I↪J):(1-rangeProj e).PosSemidef:=by
  apply projector_complement_psd
  · unfold rangeProj
    exact (Matrix.posSemidef_self_mul_conjTranspose _).isHermitian
  · unfold rangeProj
    rw[Matrix.mul_assoc,←Matrix.mul_assoc ((basisEmbed e)ᴴ),basisEmbed_isometry,Matrix.one_mul]

theorem embedMap_CP (e:I↪J):CP (embedMap e):=adMap_CP _
theorem embedMap_TP (e:I↪J):TP (embedMap e):=by
  intro X
  unfold embedMap
  rw[adMap_apply,Matrix.trace_mul_comm,←Matrix.mul_assoc,basisEmbed_isometry,Matrix.one_mul]

theorem extractMap_CP (e:I↪J) (r:I):CP (extractMap e r):=
  (adMap_CP _).add (measurePrepare_CP (rangeProj_complement e) (ketProj_psd _))

theorem extractMap_TP (e:I↪J) (r:I):TP (extractMap e r):=by
  intro X
  unfold extractMap
  rw[LinearMap.add_apply,adMap_apply,Matrix.conjTranspose_conjTranspose]
  change (((basisEmbed e)ᴴ*X*basisEmbed e)+
    (((1-rangeProj e)*X).trace • ketProj (evec r))).trace=X.trace
  rw[Matrix.trace_add,Matrix.trace_smul,proj_outer,trace_outer,inner_evec,ite_eq_left rfl,smul_eq_mul,mul_one,
    Matrix.trace_mul_comm ((basisEmbed e)ᴴ*X) (basisEmbed e),←Matrix.mul_assoc]
  change (rangeProj e*X).trace+((1-rangeProj e)*X).trace=X.trace
  rw[Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub]
  ring

theorem embed_entry (e:I↪J) (X:Op I) (i j:I):
    embedMap e X (e i) (e j)=X i j:=by
  rw[embedMap,adMap_apply]
  have h (p:I) : (basisEmbed e*X) (e i) p=X i p:=by
    simp[Matrix.mul_apply,basisEmbed,e.injective.eq_iff,ite_mul]
  simp[Matrix.mul_apply,h,basisEmbed,Matrix.conjTranspose_apply,e.injective.eq_iff,Complex.star_def,mul_ite]

theorem embed_off_left (e:I↪J) (X:Op I) (p q:J) (hp:¬∃i,p=e i):
    embedMap e X p q=0:=by
  rw[embedMap,adMap_apply]
  have h (i:I):basisEmbed e p i=0:=by simp[basisEmbed,show p≠e i by intro he;exact hp ⟨i,he⟩]
  simp[Matrix.mul_apply,h]

theorem embed_off_right (e:I↪J) (X:Op I) (p q:J) (hq:¬∃i,q=e i):
    embedMap e X p q=0:=by
  rw[embedMap,adMap_apply]
  have h (i:I):basisEmbed e q i=0:=by simp[basisEmbed,show q≠e i by intro he;exact hq ⟨i,he⟩]
  simp[Matrix.mul_apply,Matrix.conjTranspose_apply,h]

theorem extract_entry (e:I↪J) (r:I) (X:Op J) (i j:I):
    extractMap e r X i j=X (e i) (e j)+
      ((1-rangeProj e)*X).trace*(if i=r∧j=r then 1 else 0):=by
  change ((basisEmbed e)ᴴ*X*((basisEmbed e)ᴴ)ᴴ) i j+
    (((1-rangeProj e)*X).trace • ketProj (evec r)) i j=_
  rw[Matrix.conjTranspose_conjTranspose,basisEmbed_contraction]
  simp[Matrix.submatrix_apply,proj_outer,outer_evec,matrixUnit_apply]

theorem extract_embed (e:I↪J) (r:I):
    (extractMap e r).comp (embedMap e)=LinearMap.id:=by
  apply LinearMap.ext
  intro X
  have hzero:((1-rangeProj e)*embedMap e X).trace=0:=by
    rw[embedMap,adMap_apply]
    have he:(1-rangeProj e)*basisEmbed e=0:=by
      rw[Matrix.sub_mul,Matrix.one_mul,rangeProj,Matrix.mul_assoc,basisEmbed_isometry,Matrix.mul_one,sub_self]
    rw[←Matrix.mul_assoc,←Matrix.mul_assoc,he,Matrix.zero_mul,Matrix.zero_mul,Matrix.trace_zero]
  ext i j
  change extractMap e r (embedMap e X) i j=X i j
  rw[extract_entry,embed_entry,hzero,zero_mul,add_zero]

variable {m:ℕ}(q:Coeff m)
def PosLabel:Type:={i:Fin m // 0<q i}
instance posLabelFintype:Fintype (PosLabel q):=by unfold PosLabel;infer_instance
instance posLabelDecidableEq:DecidableEq (PosLabel q):=by unfold PosLabel;infer_instance
def posCount:ℕ:=Fintype.card (PosLabel q)
def posIndex:Fin (posCount q)≃PosLabel q:=(Fintype.equivFin _).symm
def posEmbedding:Fin (posCount q)↪Fin m where
  toFun i:=(posIndex q i).val
  inj' i j h:=(posIndex q).injective (Subtype.ext h)

def positiveProfile:Coeff (posCount q):=fun i=>q (posEmbedding q i)
theorem positiveProfile_pos (i:Fin (posCount q)):0<positiveProfile q i:=(posIndex q i).property

theorem posEmbedding_range (i:Fin m): (∃j:Fin (posCount q),i=posEmbedding q j)↔0<q i:=by
  constructor
  · rintro ⟨j,rfl⟩;exact positiveProfile_pos q j
  · intro h
    let x:PosLabel q:=⟨i,h⟩
    refine ⟨(posIndex q).symm x,?_⟩
    have he:(posIndex q) ((posIndex q).symm x)=x:=(posIndex q).apply_symm_apply x
    exact (congrArg (fun y:PosLabel q=>y.val) he).symm

theorem posCount_pos (hq:probability q):0<posCount q:=by
  have he:∃i:Fin m,0<q i:=by
    by_contra! h
    have hz:∀i:Fin m,q i=0:=fun i=>le_antisymm (h i) (hq.1 i)
    simpa[hz] using hq.2
  obtain ⟨i,hi⟩:=he
  letI : Nonempty (PosLabel q):=⟨⟨i,hi⟩⟩
  exact Fintype.card_pos

theorem positive_sum (hq:probability q) (f:Fin m→ℝ)
    (hz:∀i,q i=0→f i=0):
    ∑i:Fin (posCount q),f (posEmbedding q i)=∑i:Fin m,f i:=by
  classical
  calc
    _=∑i:PosLabel q,f i.val:=Fintype.sum_equiv (posIndex q) _ _ (fun i=>rfl)
    _=∑i∈univ.filter (fun i:Fin m=>0<q i),f i:=by
      change (∑i:{i:Fin m // 0<q i},f i.val)=_
      simpa only[Finset.subtype_univ] using (Finset.sum_subtype_eq_sum_filter
        (s:=(univ:Finset (Fin m))) (p:=fun i=>0<q i) f)
    _=_:=sum_subset (filter_subset _ _) (fun i _ hi=>hz i (le_antisymm (by
      by_contra! h;exact hi (mem_filter.mpr ⟨mem_univ _,h⟩)) (hq.1 i)))

theorem positiveProfile_probability (hq:probability q):probability (positiveProfile q):=by
  refine ⟨fun i=>(positiveProfile_pos q i).le,?_⟩
  unfold positiveProfile
  rw[positive_sum q hq q (fun _ h=>h),hq.2]

def labEmbedding:Label (posCount q)↪Label m where
  toFun i:=i.map (posEmbedding q)
  inj' i j h:=by cases i <;> cases j <;> simp_all [Option.map,(posEmbedding q).injective.eq_iff]

theorem labEmbedding_none:labEmbedding q none=none:=rfl
theorem labEmbedding_some (i:Fin (posCount q)):
    labEmbedding q (some i)=some (posEmbedding q i):=rfl
theorem labRange_some (i:Fin m):
    (∃j:Label (posCount q),some i=labEmbedding q j)↔0<q i:=by
  rw[←posEmbedding_range q]
  constructor
  · rintro ⟨j,h⟩
    cases j with
    | none=>simp[labEmbedding_none] at h
    | some j=>exact ⟨j,by simpa[labEmbedding_some] using h⟩
  · rintro ⟨j,h⟩;exact ⟨some j,by simp[labEmbedding_some,h]⟩

def replaceLabel (hq:probability q):Label (posCount q):=some ⟨0,posCount_pos q hq⟩
theorem replaceLabel_ne_none (hq:probability q):replaceLabel q hq≠none:=by simp[replaceLabel]

def supportEmbed:QMap (Label (posCount q)) (Label m):=embedMap (labEmbedding q)
def supportExtract (hq:probability q):QMap (Label m) (Label (posCount q)):=
    extractMap (labEmbedding q) (replaceLabel q hq)

theorem supportEmbed_CP:CP (supportEmbed q):=embedMap_CP _
theorem supportEmbed_TP:TP (supportEmbed q):=embedMap_TP _
theorem supportExtract_CP (hq:probability q):CP (supportExtract q hq):=extractMap_CP _ _
theorem supportExtract_TP (hq:probability q):TP (supportExtract q hq):=extractMap_TP _ _

theorem supportExtract_ff (hq:probability q) (X:Op (Label m)):
    supportExtract q hq X none none=X none none:=by
  unfold supportExtract
  rw[extract_entry,labEmbedding_none]
  simp[Ne.symm (replaceLabel_ne_none q hq)]

theorem supportExtract_fi (hq:probability q) (X:Op (Label m)) (i:Fin (posCount q)):
    supportExtract q hq X none (some i)=X none (some (posEmbedding q i)):=by
  unfold supportExtract
  rw[extract_entry,labEmbedding_none,labEmbedding_some]
  simp[Ne.symm (replaceLabel_ne_none q hq)]
theorem supportExtract_if (hq:probability q) (X:Op (Label m)) (i:Fin (posCount q)):
    supportExtract q hq X (some i) none=X (some (posEmbedding q i)) none:=by
  unfold supportExtract
  rw[extract_entry,labEmbedding_none,labEmbedding_some]
  simp[Ne.symm (replaceLabel_ne_none q hq)]

theorem supportExtract_labels_trace (hq:probability q) (X:Op (Label m)):
    ∑i:Fin (posCount q),supportExtract q hq X (some i) (some i)=∑i:Fin m,X (some i) (some i):=by
  have h:=extractMap_TP (labEmbedding q) (replaceLabel q hq) X
  change (supportExtract q hq X).trace=X.trace at h
  simp only[Matrix.trace,Matrix.diag,Fintype.sum_option,supportExtract_ff] at h
  exact add_left_cancel h

/-- Exact physical equality of the original channel and the supported
positive profile with local replacement of the zero input labels.
No approximation or limiting assumption on q. -/
theorem support_channel_factor (hq:probability q):
    actual q=(supportEmbed q).comp ((actual (positiveProfile q)).comp (supportExtract q hq)):=by
  have he:=labEmbedding q
  have h0 (i:Fin m) (hn:¬0<q i):flagAmplitude q i=0:=by
    unfold flagAmplitude;rw[le_antisymm (not_lt.mp hn) (hq.1 i),Real.sqrt_zero]
  have ha (i:Fin (posCount q)):flagAmplitude (positiveProfile q) i=flagAmplitude q (posEmbedding q i):=rfl
  apply LinearMap.ext
  intro X
  ext p r
  change wc (flagAmplitude q) (labelAmplitude m) X p r=
    embedMap (labEmbedding q) (wc (flagAmplitude (positiveProfile q)) (labelAmplitude (posCount q)) (supportExtract q hq X)) p r
  cases p with
  | none=>
    cases r with
    | none=>
      rw[←labEmbedding_none q,embed_entry,labEmbedding_none,wc_ff,wc_ff]
      simp only[labelAmplitude,Complex.ofReal_one,one_mul]
      exact (supportExtract_labels_trace q hq X).symm
    | some i=>
      by_cases hp:0<q i
      · obtain ⟨j,rfl⟩:=(posEmbedding_range q i).2 hp
        rw[←labEmbedding_none q,←labEmbedding_some q j,embed_entry,labEmbedding_none,labEmbedding_some,wc_fi,wc_fi,
          supportExtract_if,ha]
        simp[labelAmplitude]
      · rw[embed_off_right _ _ _ _ (fun he=>hp ((labRange_some q i).1 he)),wc_fi,h0 i hp]
        simp
  | some i=>
    cases r with
    | none=>
      by_cases hp:0<q i
      · obtain ⟨j,rfl⟩:=(posEmbedding_range q i).2 hp
        rw[←labEmbedding_none q,←labEmbedding_some q j,embed_entry,labEmbedding_none,labEmbedding_some,wc_if,wc_if,
          supportExtract_fi,ha]
        simp[labelAmplitude]
      · rw[embed_off_left _ _ _ _ (fun he=>hp ((labRange_some q i).1 he)),wc_if,h0 i hp]
        simp
    | some j=>
      by_cases hi:0<q i
      · obtain ⟨u,rfl⟩:=(posEmbedding_range q i).2 hi
        by_cases hj:0<q j
        · obtain ⟨v,rfl⟩:=(posEmbedding_range q j).2 hj
          rw[←labEmbedding_some q u,←labEmbedding_some q v,embed_entry,labEmbedding_some,labEmbedding_some,wc_ij,wc_ij,supportExtract_ff,ha]
          simp[(posEmbedding q).injective.eq_iff]
        · rw[embed_off_right _ _ _ _ (fun he=>hj ((labRange_some q j).1 he)),wc_ij]
          split_ifs with h
          · subst_vars;exact False.elim (hj hi)
          · rfl
      · rw[embed_off_left _ _ _ _ (fun he=>hi ((labRange_some q i).1 he)),wc_ij,h0 i hi]
        split_ifs <;> simp

theorem support_channel_reverse (hq:probability q):
    actual (positiveProfile q)=(supportExtract q hq).comp ((actual q).comp (supportEmbed q)):=by
  have h:(supportExtract q hq).comp (supportEmbed q)=LinearMap.id:=extract_embed _ _
  have h' (X:Op (Label (posCount q))):supportExtract q hq (supportEmbed q X)=X:=
    LinearMap.congr_fun h X
  apply LinearMap.ext
  intro X
  rw[support_channel_factor q hq]
  simp only[LinearMap.comp_apply,h']

theorem achievable_support_iff (hq:probability q) (R:ℝ):
    AchievableRate q R↔AchievableRate (positiveProfile q) R:=by
  constructor
  · intro h ε hε
    obtain ⟨N0,hN0⟩:=h ε hε
    refine ⟨N0,fun N hN=>?_⟩
    obtain ⟨K,hK,hR,p,hF⟩:=hN0 N hN
    let p':=simulateProtocol (supportExtract q hq) (supportEmbed q) (supportExtract_CP q hq) (supportExtract_TP q hq) (supportEmbed_CP q) (supportEmbed_TP q) p
    refine ⟨K,hK,hR,p',?_⟩
    unfold p'
    rw[simulateProtocol_run,←support_channel_factor q hq]
    exact hF
  · intro h ε hε
    obtain ⟨N0,hN0⟩:=h ε hε
    refine ⟨N0,fun N hN=>?_⟩
    obtain ⟨K,hK,hR,p,hF⟩:=hN0 N hN
    let p':=simulateProtocol (supportEmbed q) (supportExtract q hq) (supportEmbed_CP q) (supportEmbed_TP q) (supportExtract_CP q hq) (supportExtract_TP q hq) p
    refine ⟨K,hK,hR,p',?_⟩
    unfold p'
    rw[simulateProtocol_run,←support_channel_reverse q hq]
    exact hF

theorem excess_support (hq:probability q) {l:ℝ} (hl:0<l):
    excess (positiveProfile q) l=excess q l:=by
  unfold excess positiveProfile
  exact positive_sum q hq (fun i=>max 0 (q i-l)) (fun i hi=>by rw[hi];simp[hl.le])

theorem rightRate_support (hq:probability q) (l:ℝ):
    rightRate (positiveProfile q) l=rightRate q l:=by
  unfold rightRate positiveProfile
  exact positive_sum q hq (fun i=>q i*Real.log (q i/min (q i) l)) (fun i hi=>by simp[hi])

def rootTransfer (hq:probability q) (c:RateRoot (positiveProfile q)):RateRoot q where
  lam:=c.lam
  lam_pos:=c.lam_pos
  excess_pos:=by rw[←excess_support q hq c.lam_pos];exact c.excess_pos
  equal_rate:=by rw[←excess_support q hq c.lam_pos,←rightRate_support q hq];exact c.equal_rate

/-- Full original finite normalized profile, including every zero entry.
Natural logarithmic units; divide by ln 2 for bits per channel use.
This is PPT-preserving-assisted, not unassisted quantum capacity. -/
theorem profile_capacity (hq:probability q):
    ∃c:RateRoot q,∀R:ℝ,AchievableRate q R↔R≤c.rate:=by
  obtain ⟨c⟩:=rateRoot_exists (posCount_pos q hq) (positiveProfile_probability q hq) (positiveProfile_pos q)
  refine ⟨rootTransfer q hq c,fun R=>?_⟩
  rw[achievable_support_iff q hq,profile_capacity_positive (positiveProfile_probability q hq)
    (positiveProfile_pos q) (posCount_pos q hq) c]
  have he:(rootTransfer q hq c).rate=c.rate:=by
    unfold RateRoot.rate RateRoot.x RateRoot.T rootTransfer
    rw[←excess_support q hq c.lam_pos]
  rw[he]

def rootRestrict (hq:probability q) (c:RateRoot q):RateRoot (positiveProfile q) where
  lam:=c.lam
  lam_pos:=c.lam_pos
  excess_pos:=by rw[excess_support q hq c.lam_pos];exact c.excess_pos
  equal_rate:=by rw[excess_support q hq c.lam_pos,rightRate_support q hq];exact c.equal_rate

theorem rateRoot_unique_nonnegative (hq:probability q) (c d:RateRoot q):c.lam=d.lam:=
  rateRoot_unique (positiveProfile_pos q) (rootRestrict q hq c) (rootRestrict q hq d)

theorem rootTransfer_rate (hq:probability q) (c:RateRoot (positiveProfile q)):
    (rootTransfer q hq c).rate=c.rate:=by
  unfold RateRoot.rate RateRoot.x RateRoot.T rootTransfer
  rw[←excess_support q hq c.lam_pos]

/-- Full operational capacity AND strong converse, including zeros.
Above the exact threshold, a single fidelity bound tending to zero
holds uniformly over every target dimension and adaptive physical
protocol. The bound is the explicit polynomial/exponential expression
converseTail for the positive support. -/
theorem profile_capacity_strong (hq:probability q):
    ∃c:RateRoot q,(∀R:ℝ,AchievableRate q R↔R≤c.rate)∧
      ∀η:ℝ,0<η→∃bound:ℕ→ℝ,Tendsto bound atTop (𝓝 0)∧
        ∀(N K:ℕ),0<K→∀p:Protocol m (finWire K) (finWire K) N,
          Real.exp ((N:ℝ)*(c.rate+η))≤(K:ℝ)→
          pairing (phi K) (run (actual q) p)≤bound N:=by
  obtain ⟨c⟩:=rateRoot_exists (posCount_pos q hq) (positiveProfile_probability q hq) (positiveProfile_pos q)
  refine ⟨rootTransfer q hq c,?_,?_⟩
  · intro R
    rw[achievable_support_iff q hq,rootTransfer_rate q hq]
    exact profile_capacity_positive (positiveProfile_probability q hq) (positiveProfile_pos q) (posCount_pos q hq) c R
  · intro η hη
    refine ⟨converseTail c η,converseTail_limit (positiveProfile_pos q) c hη,?_⟩
    intro N K hK p hRate
    rw[rootTransfer_rate q hq] at hRate
    let p':=simulateProtocol (supportExtract q hq) (supportEmbed q) (supportExtract_CP q hq) (supportExtract_TP q hq)
      (supportEmbed_CP q) (supportEmbed_TP q) p
    have h:=profile_fidelity_upper (positiveProfile_probability q hq) (positiveProfile_pos q) (posCount_pos q hq) c hK p' hη hRate
    change pairing (phi K) (run (actual (positiveProfile q)) p')≤converseTail c η N at h
    unfold p' at h
    rwa[simulateProtocol_run,←support_channel_factor q hq] at h

#print axioms support_channel_factor
#print axioms achievable_support_iff
#print axioms profile_capacity
#print axioms profile_capacity_strong
#print axioms rateRoot_unique_nonnegative
end
end General
end PlatypusPPT
