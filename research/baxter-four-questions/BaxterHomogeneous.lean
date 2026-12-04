module
public import NLFTHalfProject
public import Mathlib.Data.Fin.Rev
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

/-- Positive-order part of the homogeneous spectral factor. The
index n denotes degree n+1 in the quadratic symbol X. -/
def homPos (X:Laurent) : ℕ → Laurent
  | 0 => halfNeg X
  | n+1 => halfNeg (∑ i:Fin (n+1),homPos X i.val * reflect (homPos X (n-i.val)))
termination_by n => n
decreasing_by all_goals omega

/-- All homogeneous orders, including the constant 1. -/
def homogeneous (X:Laurent) : ℕ → Laurent
  | 0 => 1
  | n+1 => homPos X n

@[simp] lemma homogeneous_zero (X:Laurent):homogeneous X 0=1:=rfl
@[simp] lemma homogeneous_one (X:Laurent):homogeneous X 1=halfNeg X:=by
  rw [homogeneous,homPos]

lemma homPos_zero (X:Laurent):homPos X 0=halfNeg X:=by rw [homPos]
lemma homPos_next (X:Laurent)(n:ℕ):
    homPos X (n+1)=halfNeg (∑ i:Fin (n+1),homPos X i.val*reflect (homPos X (n-i.val))) := by
  rw [homPos]

lemma homogeneous_next (X:Laurent)(n:ℕ):
    homogeneous X (n+2)=halfNeg (∑ i:Fin (n+1),
      homogeneous X (i.val+1)*reflect (homogeneous X (n-i.val+1))) := by
  change homPos X (n+1)=_
  exact homPos_next X n

lemma posCoef_zero:PosCoef (0:Laurent):=by intro k;simp

lemma posCoef_add {p q:Laurent}(hp:PosCoef p)(hq:PosCoef q):PosCoef (p+q):=by
  intro k
  rw [coef_add,(hp k).1,(hq k).1,←Complex.ofReal_add,Complex.ofReal_re]
  exact ⟨rfl,add_nonneg (hp k).2 (hq k).2⟩

lemma posCoef_sum {ι:Type*}(S:Finset ι)(f:ι→Laurent)
    (h:∀ i∈S,PosCoef (f i)):PosCoef (∑ i∈S,f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using posCoef_zero
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact posCoef_add (h a (Finset.mem_insert_self _ _))
      (ih (fun i hi=>h i (Finset.mem_insert_of_mem hi)))

lemma posCoef_scale {p:Laurent}(hp:PosCoef p)(c:ℝ)(hc:0≤c):
    PosCoef (scalar (c:ℂ)*p) := by
  intro k
  rw [coef_scalar_mul,(hp k).1,←Complex.ofReal_mul,Complex.ofReal_re]
  exact ⟨rfl,mul_nonneg hc (hp k).2⟩

lemma posCoef_pow {p:Laurent}(hp:PosCoef p)(n:ℕ):PosCoef (p^n) := by
  induction n with
  | zero => simpa using posCoef_one
  | succ n ih => rw [pow_succ];exact posCoef_mul _ _ ih hp

lemma positive_major_self {p:Laurent}(hp:PosCoef p):Major p p := by
  refine ⟨hp,fun k=>?_⟩
  rw [(hp k).1,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp k).2,Complex.ofReal_re]

lemma major_add {p q r s:Laurent}(hp:Major p q)(hr:Major r s):
    Major (p+r) (q+s) := by
  refine ⟨posCoef_add hp.positive hr.positive,?_⟩
  intro k
  rw [coef_add,coef_add,Complex.add_re]
  exact (norm_add_le _ _).trans (add_le_add (hp.bound k) (hr.bound k))

lemma major_sum {ι:Type*}(S:Finset ι)(p q:ι→Laurent)
    (h:∀ i∈S,Major (p i) (q i)):Major (∑ i∈S,p i) (∑ i∈S,q i) := by
  classical
  induction S using Finset.induction_on with
  | empty => refine ⟨by simpa using posCoef_zero,?_⟩;simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact major_add (h a (Finset.mem_insert_self _ _))
      (ih (fun i hi=>h i (Finset.mem_insert_of_mem hi)))

lemma scalar_sum_hom {ι:Type*}(S:Finset ι)(f:ι→ℂ):
    scalar (∑ i∈S,f i)=∑ i∈S,scalar (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => rw [Finset.sum_insert ha,scalar_add,ih,Finset.sum_insert ha]

lemma reflect_pow_hom (p:Laurent)(n:ℕ):reflect (p^n)=(reflect p)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,reflect_mul,ih,pow_succ]

lemma support_sum_hom {ι:Type*}(S:Finset ι)(f:ι→Laurent)(P:ℤ→Prop)
    (h:∀ i∈S,HasSupport (f i) P):HasSupport (∑ i∈S,f i) P := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using support_zero P
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact support_add (h a (Finset.mem_insert_self _ _))
      (ih (fun i hi=>h i (Finset.mem_insert_of_mem hi)))

/-- Convolution in the order index is exactly Hermitian; no reality
assumption on its individual summands is required. -/
lemma homSum_reflect (X:Laurent)(n:ℕ):
    reflect (∑ i:Fin (n+1),homPos X i.val*reflect (homPos X (n-i.val))) =
      ∑ i:Fin (n+1),homPos X i.val*reflect (homPos X (n-i.val)) := by
  rw [reflect_sum]
  simp_rw [reflect_mul,reflect_reflect]
  refine (Equiv.sum_comp Fin.revPerm _).symm.trans ?_
  apply Finset.sum_congr rfl
  intro i hi
  rw [Fin.revPerm_apply,Fin.val_rev]
  have h:(n+1)-(i.val+1)=n-i.val:=by omega
  rw [h,show n-(n-i.val)=i.val by omega]
  exact mul_comm _ _

lemma homPos_positive {X:Laurent}(hX:PosCoef X)(n:ℕ):PosCoef (homPos X n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [homPos_zero];exact halfNeg_pos hX
    | succ n =>
      rw [homPos_next]
      apply halfNeg_pos
      apply posCoef_sum
      intro i hi
      exact posCoef_mul _ _ (ih _ (by omega)) (posCoef_reflect (ih _ (by omega)))

lemma homogeneous_pos {X:Laurent}(hX:PosCoef X)(n:ℕ):PosCoef (homogeneous X n) := by
  cases n with
  | zero => exact posCoef_one
  | succ n => exact homPos_positive hX n

lemma antiBand_weaken_hom {p:Laurent}{D E:ℕ}(hp:AntiBand D p)(h:D≤E):
    AntiBand E p := by
  intro j hj
  have H:=hp j hj
  have he:(D:ℤ)≤E:=by exact_mod_cast h
  exact ⟨by omega,H.2⟩

lemma homPos_band {X:Laurent}{D:ℕ}(hX:Band D X)(n:ℕ):
    AntiBand ((n+1)*D) (homPos X n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [homPos_zero];simpa using halfNeg_band hX
    | succ n =>
      rw [homPos_next]
      apply halfNeg_band
      apply support_sum_hom
      intro i hi
      exact antiBand_reflect_mul
        (antiBand_weaken_hom (ih i.val (by omega)) (Nat.mul_le_mul_right _ (by omega)))
        (antiBand_weaken_hom (ih (n-i.val) (by omega)) (Nat.mul_le_mul_right _ (by omega)))

lemma homogeneous_band {X:Laurent}{D:ℕ}(hX:Band D X)(n:ℕ):
    AntiBand (n*D) (homogeneous X n) := by
  cases n with
  | zero => simp [homogeneous_zero,antiBand_one]
  | succ n => exact homPos_band hX n

/-- Finite coefficient-count envelope. Independent of bank size. -/
def homCount : ℕ → ℕ
  | 0 => 1
  | n+1 => ∑ i:Fin (n+1),homCount i.val*homCount (n-i.val)
termination_by n => n
decreasing_by all_goals omega

def homogeneousCount : ℕ → ℕ
  | 0 => 1
  | n+1 => homCount n

lemma homCount_zero:homCount 0=1:=by rw [homCount]
lemma homCount_next (n:ℕ):homCount (n+1)=∑ i:Fin (n+1),homCount i.val*homCount (n-i.val):=by
  rw [homCount]

lemma homPos_major {X:Laurent}(hX:PosCoef X)(hR:reflect X=X)(n:ℕ):
    Major (homPos X n) (scalar (homCount n:ℂ)*X^(n+1)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [homPos_zero,homCount_zero,Nat.cast_one,scalar_one,one_mul,pow_one]
      exact major_halfNeg (positive_major_self hX)
    | succ n =>
      rw [homPos_next]
      apply major_halfNeg
      have hsum:
          Major (∑ i:Fin (n+1),homPos X i.val*reflect (homPos X (n-i.val)))
            (∑ i:Fin (n+1),scalar ((homCount i.val*homCount (n-i.val):ℕ):ℂ)*X^(n+2)) := by
        apply major_sum
        intro i hi
        have h:=major_mul (ih i.val (by omega)) (major_reflect (ih (n-i.val) (by omega)))
        have he:(scalar (homCount i.val:ℂ)*X^(i.val+1))*
            reflect (scalar (homCount (n-i.val):ℂ)*X^(n-i.val+1)) =
            scalar ((homCount i.val*homCount (n-i.val):ℕ):ℂ)*X^(n+2) := by
          rw [reflect_mul,reflect_scalar,reflect_pow_hom,hR]
          have hs:star (homCount (n-i.val):ℂ)=(homCount (n-i.val):ℂ):=by simp
          rw [hs]
          calc
            _ = (scalar (homCount i.val:ℂ)*scalar (homCount (n-i.val):ℂ)) *
                (X^(i.val+1)*X^(n-i.val+1)):=by ring
            _ = _ := by
              rw [scalar_mul_scalar,←Nat.cast_mul,←pow_add,
                show i.val+1+(n-i.val+1)=n+2 by omega]
        rw [he] at h
        exact h
      convert hsum using 1
      rw [homCount_next,Nat.cast_sum,scalar_sum_hom,Finset.sum_mul]

lemma homogeneous_major {X:Laurent}(hX:PosCoef X)(hR:reflect X=X)(n:ℕ):
    Major (homogeneous X n) (scalar (homogeneousCount n:ℂ)*X^n) := by
  cases n with
  | zero => simpa [homogeneous,homogeneousCount] using major_one
  | succ n => exact homPos_major hX hR n

lemma eval_pos_mass {p:Laurent}(hp:PosCoef p):
    evalL p 1 one_ne_zero=(Wnorm p:ℂ) := by
  rw [eval_expand,Wnorm,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h:=hp i
  rw [one_zpow,mul_one,h.1]
  simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.2]

lemma Wnorm_pos_add {p q:Laurent}(hp:PosCoef p)(hq:PosCoef q):
    Wnorm (p+q)=Wnorm p+Wnorm q := by
  have h:=eval_add p q 1 one_ne_zero
  rw [eval_pos_mass (posCoef_add hp hq),eval_pos_mass hp,eval_pos_mass hq] at h
  exact_mod_cast h

lemma Wnorm_pos_mul {p q:Laurent}(hp:PosCoef p)(hq:PosCoef q):
    Wnorm (p*q)=Wnorm p*Wnorm q := by
  have h:=eval_mul p q 1 one_ne_zero
  rw [eval_pos_mass (posCoef_mul _ _ hp hq),eval_pos_mass hp,eval_pos_mass hq] at h
  exact_mod_cast h

lemma Wnorm_pos_sum {ι:Type*}(S:Finset ι)(p:ι→Laurent)
    (h:∀ i∈S,PosCoef (p i)):Wnorm (∑ i∈S,p i)=∑ i∈S,Wnorm (p i) := by
  rw [←Complex.ofReal_inj,Complex.ofReal_sum,←eval_pos_mass (posCoef_sum S p h),eval_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact eval_pos_mass (h i hi)

lemma halfNeg_mass {p:Laurent}(hp:PosCoef p)(hR:reflect p=p):
    Wnorm (halfNeg p)=Wnorm p/2 := by
  have h:=congrArg Wnorm (halfNeg_complete p hR)
  rw [Wnorm_pos_add (halfNeg_pos hp) (posCoef_reflect (halfNeg_pos hp)),Wnorm_reflect] at h
  linarith

lemma homPos_mass_zero {X:Laurent}(hX:PosCoef X)(hR:reflect X=X):
    Wnorm (homPos X 0)=Wnorm X/2 := by rw [homPos_zero,halfNeg_mass hX hR]

lemma homPos_mass_next {X:Laurent}(hX:PosCoef X)(n:ℕ):
    Wnorm (homPos X (n+1))=(∑ i:Fin (n+1),
      Wnorm (homPos X i.val)*Wnorm (homPos X (n-i.val)))/2 := by
  rw [homPos_next,halfNeg_mass]
  · congr 1
    rw [Wnorm_pos_sum]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [Wnorm_pos_mul (homPos_positive hX _) (posCoef_reflect (homPos_positive hX _)),
        Wnorm_reflect]
    · intro i hi
      exact posCoef_mul _ _ (homPos_positive hX _) (posCoef_reflect (homPos_positive hX _))
  · apply posCoef_sum
    intro i hi
    exact posCoef_mul _ _ (homPos_positive hX _) (posCoef_reflect (homPos_positive hX _))
  · exact homSum_reflect X n

lemma homogeneous_mass_next {X:Laurent}(hX:PosCoef X)(n:ℕ):
    Wnorm (homogeneous X (n+2))=(∑ i:Fin (n+1),
      Wnorm (homogeneous X (i.val+1))*Wnorm (homogeneous X (n-i.val+1)))/2 :=
  homPos_mass_next hX n

#print axioms homogeneous_next
#print axioms homSum_reflect
#print axioms homogeneous_pos
#print axioms homogeneous_band
#print axioms homogeneous_major
#print axioms homogeneous_mass_next
end BaxterNLFT
end
