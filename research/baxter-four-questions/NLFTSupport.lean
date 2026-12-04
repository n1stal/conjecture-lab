module
public import NLFTTransfer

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

lemma support_scalar_mul {p:Laurent}{P:ℤ→Prop}(hp:HasSupport p P)(c:ℂ):
    HasSupport (scalar c*p) P := by
  intro n hn
  by_contra h
  exact (mem_supp_iff _ _).mp hn (by rw [coef_scalar_mul,coef_zero_of_support hp h,mul_zero])

lemma support_mul_scalar {p:Laurent}{P:ℤ→Prop}(hp:HasSupport p P)(c:ℂ):
    HasSupport (p*scalar c) P := by rw [mul_comm];exact support_scalar_mul hp c

lemma support_sign_mul {p:Laurent}{P:ℤ→Prop}(hp:HasSupport p P)(s:Mode):
    HasSupport (signL s*p) P := by unfold signL;exact support_scalar_mul hp _

lemma support_mul_mono {p:Laurent}{P:ℤ→Prop}(hp:HasSupport p P)(k:ℤ)(c:ℂ):
    HasSupport (p*mono k c) (fun j=>P (j-k)) := by
  intro n hn
  by_contra h
  exact (mem_supp_iff _ _).mp hn (by rw [coef_mul_mono,coef_zero_of_support hp h,zero_mul])

lemma block_succ_a (s:Mode)(F:ℤ→ℂ)(lo:ℤ)(n:ℕ):
    (block s F lo (n+1)).a=
      (block s F lo n).a*scalar (normalizer s (F (lo+(n:ℤ))):ℂ)+
      signL s*((block s F lo n).b*
        mono (-(lo+(n:ℤ))) (star ((normalizer s (F (lo+(n:ℤ))):ℂ)*F (lo+(n:ℤ))))) := by
  rw [block_succ]
  simp [pairMul,transfer,mul_assoc]

lemma block_succ_b (s:Mode)(F:ℤ→ℂ)(lo:ℤ)(n:ℕ):
    (block s F lo (n+1)).b=
      (block s F lo n).a*mono (lo+(n:ℤ)) ((normalizer s (F (lo+(n:ℤ))):ℂ)*F (lo+(n:ℤ)))+
      (block s F lo n).b*scalar (normalizer s (F (lo+(n:ℤ))):ℂ) := by
  rw [block_succ]
  simp [pairMul,transfer]

/-- Genuine one-sided diagonal support and original native interval
off-diagonal support. The diagonal degree is at most len-1. -/
theorem block_support (s:Mode)(F:ℤ→ℂ)(lo:ℤ)(n:ℕ):
    HasSupport (block s F lo n).a (fun j=> -((n-1:ℕ):ℤ)≤j ∧ j≤0) ∧
    HasSupport (block s F lo n).b (fun j=>lo≤j ∧ j<lo+(n:ℤ)) := by
  induction n with
  | zero =>
    rw [block_zero]
    exact ⟨support_one _ (by norm_num),support_zero _⟩
  | succ n ih =>
    obtain ⟨ha,hb⟩:=ih
    let p:=block s F lo n
    let k:ℤ:=lo+(n:ℤ)
    let z:ℂ:=(normalizer s (F k):ℂ)
    have hA:HasSupport (p.a*scalar z) (fun j=> -(n:ℤ)≤j ∧ j≤0) := by
      refine support_weaken (Q:=fun j=> -(n:ℤ)≤j ∧ j≤0) (support_mul_scalar ha z) ?_
      intro j hj
      have hn : ((n-1:ℕ):ℤ)≤(n:ℤ) := by exact_mod_cast Nat.sub_le n 1
      omega
    have hB₁:HasSupport (p.b*mono (-k) (star (z*F k))) (fun j=> -(n:ℤ)≤j ∧ j≤0) := by
      refine support_weaken (Q:=fun j=> -(n:ℤ)≤j ∧ j≤0) (support_mul_mono hb (-k) (star (z*F k))) ?_
      intro j hj
      dsimp [k] at hj
      omega
    have hB:HasSupport (signL s*(p.b*mono (-k) (star (z*F k)))) (fun j=> -(n:ℤ)≤j ∧ j≤0) :=
      support_sign_mul hB₁ s
    have hC:HasSupport (p.a*mono k (z*F k)) (fun j=>lo≤j ∧ j<lo+((n+1:ℕ):ℤ)) := by
      refine support_weaken (Q:=fun j=>lo≤j ∧ j<lo+((n+1:ℕ):ℤ)) (support_mul_mono ha k (z*F k)) ?_
      intro j hj
      have hn : ((n-1:ℕ):ℤ)≤(n:ℤ) := by exact_mod_cast Nat.sub_le n 1
      dsimp [k] at hj
      push_cast
      omega
    have hD:HasSupport (p.b*scalar z) (fun j=>lo≤j ∧ j<lo+((n+1:ℕ):ℤ)) := by
      refine support_weaken (Q:=fun j=>lo≤j ∧ j<lo+((n+1:ℕ):ℤ)) (support_mul_scalar hb z) ?_
      intro j hj
      push_cast
      omega
    rw [block_succ_a,block_succ_b]
    constructor
    · simpa [p,k,z] using support_add hA hB
    · exact support_add hC hD

lemma block_a_nonpos (s:Mode)(F:ℤ→ℂ)(lo:ℤ)(n:ℕ):
    HasSupport (block s F lo n).a (fun j=>j≤0) :=
  support_weaken (block_support s F lo n).1 (fun _ hj=>hj.2)

lemma block_b_native (s:Mode)(F:ℤ→ℂ)(lo:ℤ)(n:ℕ):
    HasSupport (block s F lo n).b (fun j=>lo≤j ∧ j<lo+(n:ℤ)) :=
  (block_support s F lo n).2

lemma block_b_above_zero (s:Mode)(F:ℤ→ℂ)(lo:ℤ)(n:ℕ){j:ℤ}
    (hj:lo+(n:ℤ)≤j):coef (block s F lo n).b j=0 := by
  apply coef_zero_of_support (block_b_native s F lo n)
  omega

def normalizerProduct (s:Mode)(F:ℤ→ℂ)(lo:ℤ)(n:ℕ):ℝ :=
  ∏ i ∈ Finset.range n,normalizer s (F (lo+(i:ℤ)))

@[simp] theorem normalizerProduct_zero (s:Mode)(F:ℤ→ℂ)(lo:ℤ):
    normalizerProduct s F lo 0=1:=by simp [normalizerProduct]

theorem normalizerProduct_succ (s:Mode)(F:ℤ→ℂ)(lo:ℤ)(n:ℕ):
    normalizerProduct s F lo (n+1)=normalizerProduct s F lo n*
      normalizer s (F (lo+(n:ℤ))) := by
  simp [normalizerProduct,Finset.prod_range_succ]

/-- Exact constant diagonal coefficient of the physical ordered product. -/
theorem block_a_const (s:Mode)(F:ℤ→ℂ)(lo:ℤ)(n:ℕ):
    coef (block s F lo n).a 0=(normalizerProduct s F lo n:ℂ) := by
  induction n with
  | zero => simp [pairOne]
  | succ n ih =>
    rw [block_succ_a,coef_add,coef_mul_scalar]
    have hb : coef (block s F lo n).b (lo+(n:ℤ))=0:=block_b_above_zero s F lo n le_rfl
    unfold signL
    rw [coef_scalar_mul,coef_mul_mono]
    rw [show (0:ℤ)-(-(lo+(n:ℤ)))=lo+(n:ℤ) by omega,hb,zero_mul,mul_zero,add_zero,ih,
      normalizerProduct_succ,Complex.ofReal_mul]

theorem normalizerProduct_pos (s:Mode)(F:ℤ→ℂ)(lo:ℤ)(n:ℕ)
    (h:∀ j,Admissible s (F j)):0<normalizerProduct s F lo n := by
  unfold normalizerProduct
  exact Finset.prod_pos (fun i _=>normalizer_pos _ _ (h _))

theorem normalizerProduct_compact_le_one (F:ℤ→ℂ)(lo:ℤ)(n:ℕ):
    normalizerProduct .compact F lo n≤1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [normalizerProduct_succ]
    exact (mul_le_mul ih (normalizer_compact_le_one _) (le_of_lt (normalizer_pos _ _ (admissible_compact _))) (by norm_num)).trans_eq (one_mul _)

lemma intervalList_add (F:ℤ→ℂ)(lo:ℤ)(n m:ℕ):
    intervalList F lo (n+m)=intervalList F lo n++intervalList F (lo+(n:ℤ)) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show n+(m+1)=n+m+1 by omega,intervalList_succ,ih,intervalList_succ,List.append_assoc]
    have he:lo+((n+m:ℕ):ℤ)=lo+(n:ℤ)+(m:ℤ):=by push_cast;ring
    rw [he]

/-- Exact splitting identity at a native integer cutoff. -/
theorem block_add (s:Mode)(F:ℤ→ℂ)(lo:ℤ)(n m:ℕ):
    block s F lo (n+m)=pairMul s (block s F lo n) (block s F (lo+(n:ℤ)) m) := by
  unfold block
  rw [intervalList_add,finiteProduct_append]

theorem normalizerProduct_add (s:Mode)(F:ℤ→ℂ)(lo:ℤ)(n m:ℕ):
    normalizerProduct s F lo (n+m)=normalizerProduct s F lo n*
      normalizerProduct s F (lo+(n:ℤ)) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show n+(m+1)=n+m+1 by omega,normalizerProduct_succ,ih,normalizerProduct_succ,mul_assoc]
    rw [show lo+((n+m:ℕ):ℤ)=lo+(n:ℤ)+(m:ℤ) by push_cast;ring]

def blockMass (F:ℤ→ℂ)(lo:ℤ)(n:ℕ):ℝ :=
  ∑ i ∈ Finset.range n,‖F (lo+(i:ℤ))‖

@[simp] theorem blockMass_zero (F:ℤ→ℂ)(lo:ℤ):blockMass F lo 0=0:=by simp [blockMass]
theorem blockMass_succ (F:ℤ→ℂ)(lo:ℤ)(n:ℕ):
    blockMass F lo (n+1)=blockMass F lo n+‖F (lo+(n:ℤ))‖ := by
  simp [blockMass,Finset.sum_range_succ]

theorem blockMass_nonneg (F:ℤ→ℂ)(lo:ℤ)(n:ℕ):0≤blockMass F lo n := by
  apply Finset.sum_nonneg;intro i hi;exact norm_nonneg _

/-- Physical forward norm bound with the actual scalar product. -/
theorem block_norm_le (s:Mode)(F:ℤ→ℂ)(lo:ℤ)(n:ℕ)
    (h:∀ j,Admissible s (F j)):
    pairNorm (block s F lo n)≤normalizerProduct s F lo n*Real.exp (blockMass F lo n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let c:=F (lo+(n:ℤ))
    have hn:=normalizer_pos s c (h _)
    have he:1+‖c‖≤Real.exp ‖c‖:=by linarith [Real.add_one_le_exp ‖c‖]
    rw [block_succ,normalizerProduct_succ,blockMass_succ,Real.exp_add]
    calc
      _ ≤ pairNorm (block s F lo n)*pairNorm (transfer s (lo+(n:ℤ)) c):=pairNorm_mul_le _ _ _
      _ ≤ (normalizerProduct s F lo n*Real.exp (blockMass F lo n))*
          pairNorm (transfer s (lo+(n:ℤ)) c):=mul_le_mul_of_nonneg_right ih (pairNorm_nonneg _)
      _ = normalizerProduct s F lo n*Real.exp (blockMass F lo n)*
          (normalizer s c*(1+‖c‖)):=by rw [pairNorm_transfer _ _ _ (h _)]
      _ ≤ normalizerProduct s F lo n*Real.exp (blockMass F lo n)*
          (normalizer s c*Real.exp ‖c‖):=by
        apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hn.le)
        exact mul_nonneg (normalizerProduct_pos s F lo n h).le (Real.exp_pos _).le
      _ = _ := by dsimp [c];ring

/-- Actual top coefficient peeling, independent of outer factorization. -/
theorem block_last_coef (s:Mode)(F:ℤ→ℂ)(lo:ℤ)(n:ℕ):
    coef (block s F lo (n+1)).b (lo+(n:ℤ))=
      (normalizerProduct s F lo (n+1):ℂ)*F (lo+(n:ℤ)) := by
  rw [block_succ_b,coef_add,coef_mul_mono,sub_self,coef_mul_scalar,
    block_b_above_zero s F lo n le_rfl,zero_mul,add_zero,block_a_const,
    normalizerProduct_succ,Complex.ofReal_mul,mul_assoc]

#print axioms block_support
#print axioms block_a_const
#print axioms block_add
#print axioms block_norm_le
#print axioms block_last_coef
end BaxterNLFT
end

