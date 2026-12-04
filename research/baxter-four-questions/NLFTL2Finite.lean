module
public import NLFTSupport

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

/-- The exact square norm of the finite Fourier coefficient sequence. -/
def l2Sq (p:Laurent):ℝ := ∑ n ∈ supp p,‖coef p n‖^2

lemma l2Sq_nonneg (p:Laurent):0≤l2Sq p := by
  apply Finset.sum_nonneg
  intro i hi
  positivity

@[simp] lemma l2Sq_zero:l2Sq 0=0:=by simp [l2Sq]
@[simp] lemma l2Sq_one:l2Sq 1=1:=by
  change (∑ n ∈ (Finsupp.single (0:ℤ) (1:ℂ)).support,
    ‖Finsupp.single (0:ℤ) (1:ℂ) n‖^2)=1
  rw [Finsupp.support_single _ one_ne_zero,Finset.sum_singleton,Finsupp.single_eq_same,norm_one,one_pow]

lemma coef_norm_square (p:Laurent):
    coef (p*reflect p) 0=(l2Sq p:ℂ) := by
  rw [coef_mul_left]
  unfold l2Sq
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [coef_reflect,show -(0-i)=i by omega,Complex.ofReal_pow]
  exact Complex.mul_conj' _

lemma l2Sq_sub_one (p:Laurent):
    l2Sq (p-1)=l2Sq p+1-2*(coef p 0).re := by
  have h: (p-1)*reflect (p-1)=p*reflect p-p-reflect p+1 := by
    rw [reflect_sub,reflect_one]
    ring
  have he:=congrArg (fun f:Laurent=>(coef f 0).re) h
  rw [coef_norm_square] at he
  simp only [Complex.ofReal_re,coef_add,coef_sub,coef_norm_square,coef_reflect,neg_zero,
    coef_one,ite_eq_left rfl,Complex.add_re,Complex.sub_re,Complex.one_re] at he
  simp at he
  linarith

def pairL2Sq (p:LoopPair):ℝ := l2Sq p.a+l2Sq p.b
def pairSub (p q:LoopPair):LoopPair := ⟨p.a-q.a,p.b-q.b⟩

lemma pairL2Sq_nonneg (p:LoopPair):0≤pairL2Sq p :=
  add_nonneg (l2Sq_nonneg _) (l2Sq_nonneg _)

lemma pairDet_compact_const (p:LoopPair):
    coef (pairDet .compact p) 0=(pairL2Sq p:ℂ) := by
  have he:pairDet .compact p=p.a*reflect p.a+p.b*reflect p.b:=by
    simp [pairDet]
  rw [he,coef_add,coef_norm_square,coef_norm_square]
  simp [pairL2Sq,Complex.ofReal_add]

lemma pairL2Sq_unit (p:LoopPair)(h:pairDet .compact p=1):
    pairL2Sq p=1 := by
  have he:=pairDet_compact_const p
  rw [h,coef_one,ite_eq_left rfl] at he
  have hr:=congrArg Complex.re he
  simpa using hr.symm

lemma pairL2Sq_mul_right (p q:LoopPair)(h:pairDet .compact q=1):
    pairL2Sq (pairMul .compact p q)=pairL2Sq p := by
  have he:=congrArg (fun f:Laurent=>(coef f 0).re) (pairDet_mul .compact p q)
  rw [h,mul_one,pairDet_compact_const,pairDet_compact_const] at he
  simpa using he

lemma pairL2Sq_mul_left (p q:LoopPair)(h:pairDet .compact p=1):
    pairL2Sq (pairMul .compact p q)=pairL2Sq q := by
  have he:=congrArg (fun f:Laurent=>(coef f 0).re) (pairDet_mul .compact p q)
  rw [h,one_mul,pairDet_compact_const,pairDet_compact_const] at he
  simpa using he

lemma pairMul_sub_left (s:Mode)(p q r:LoopPair):
    pairSub (pairMul s p r) (pairMul s q r)=pairMul s (pairSub p q) r := by
  apply loop_ext <;> simp [pairSub,pairMul] <;> ring

lemma pairMul_sub_right (s:Mode)(p q r:LoopPair):
    pairSub (pairMul s r p) (pairMul s r q)=pairMul s r (pairSub p q) := by
  apply loop_ext <;> simp [pairSub,pairMul] <;> ring

theorem pair_distance_right (p q r:LoopPair)(h:pairDet .compact r=1):
    pairL2Sq (pairSub (pairMul .compact p r) (pairMul .compact q r))=
      pairL2Sq (pairSub p q) := by
  rw [pairMul_sub_left,pairL2Sq_mul_right _ _ h]

theorem pair_distance_left (p q r:LoopPair)(h:pairDet .compact r=1):
    pairL2Sq (pairSub (pairMul .compact r p) (pairMul .compact r q))=
      pairL2Sq (pairSub p q) := by
  rw [pairMul_sub_right,pairL2Sq_mul_left _ _ h]

/-- Actual finite interval distance to the identity in Fourier L2. -/
theorem block_identity_distance (F:ℤ→ℂ)(lo:ℤ)(n:ℕ):
    pairL2Sq (pairSub (block .compact F lo n) pairOne)=
      2*(1-normalizerProduct .compact F lo n) := by
  have hunit:=pairL2Sq_unit _ (block_det .compact F lo n (fun k=>admissible_compact _))
  unfold pairL2Sq pairSub pairOne at *
  simp only [sub_zero,l2Sq_sub_one,block_a_const,Complex.ofReal_re]
  linarith

lemma one_sub_normalizer_le (c:ℂ):1-normalizer .compact c≤‖c‖^2 := by
  let y:=normalizer .compact c
  have hy:0<y:=normalizer_pos _ _ (admissible_compact _)
  have hy1:y≤1:=normalizer_compact_le_one c
  have h:=normalizer_sq .compact c (admissible_compact c)
  change y^2*(1-(-1:ℝ)*‖c‖^2)=1 at h
  have hy_sq:y^2≤y:=by nlinarith [mul_nonneg hy.le (sub_nonneg.mpr hy1)]
  have hy_sq1:y^2≤1:=hy_sq.trans hy1
  have hh:=mul_le_mul_of_nonneg_right hy_sq1 (sq_nonneg ‖c‖)
  change 1-y≤‖c‖^2
  nlinarith

def blockEnergy (F:ℤ→ℂ)(lo:ℤ)(n:ℕ):ℝ :=
  ∑ i ∈ Finset.range n,‖F (lo+(i:ℤ))‖^2

@[simp] lemma blockEnergy_zero (F:ℤ→ℂ)(lo:ℤ):blockEnergy F lo 0=0:=by simp [blockEnergy]
lemma blockEnergy_succ (F:ℤ→ℂ)(lo:ℤ)(n:ℕ):
    blockEnergy F lo (n+1)=blockEnergy F lo n+‖F (lo+(n:ℤ))‖^2 := by
  simp [blockEnergy,Finset.sum_range_succ]

lemma one_sub_product_le_energy (F:ℤ→ℂ)(lo:ℤ)(n:ℕ):
    1-normalizerProduct .compact F lo n≤blockEnergy F lo n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [normalizerProduct_succ,blockEnergy_succ]
    let p:=normalizerProduct .compact F lo n
    let t:=normalizer .compact (F (lo+(n:ℤ)))
    have hp:0≤p:=(normalizerProduct_pos .compact F lo n (fun k=>admissible_compact _)).le
    have hp1:p≤1:=normalizerProduct_compact_le_one F lo n
    have ht1:t≤1:=normalizer_compact_le_one _
    have ht:=one_sub_normalizer_le (F (lo+(n:ℤ)))
    change 1-p≤blockEnergy F lo n at ih
    change 1-t≤‖F (lo+(n:ℤ))‖^2 at ht
    change 1-p*t≤blockEnergy F lo n+‖F (lo+(n:ℤ))‖^2
    have hm:=mul_le_mul_of_nonneg_right hp1 (sub_nonneg.mpr ht1)
    nlinarith

theorem block_identity_distance_le (F:ℤ→ℂ)(lo:ℤ)(n:ℕ):
    pairL2Sq (pairSub (block .compact F lo n) pairOne)≤2*blockEnergy F lo n := by
  rw [block_identity_distance]
  linarith [one_sub_product_le_energy F lo n]

#print axioms coef_norm_square
#print axioms pair_distance_left
#print axioms pair_distance_right
#print axioms block_identity_distance
#print axioms block_identity_distance_le
end BaxterNLFT
end

