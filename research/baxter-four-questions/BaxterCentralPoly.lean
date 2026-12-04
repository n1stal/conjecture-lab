module
public import NLFTAntiEval
public import NLFTListGeometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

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

lemma central_cos_pos (θ:ℝ)(hθ:0≤θ)(hθ':θ<Real.pi/2):0<Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hθ'⟩

lemma central_sin_nonneg (θ:ℝ)(hθ:0≤θ)(hθ':θ<Real.pi/2):0≤Real.sin θ :=
  Real.sin_nonneg_of_nonneg_of_le_pi hθ (by linarith [Real.pi_pos])

lemma normalizer_tan (θ:ℝ)(hθ:0≤θ)(hθ':θ<Real.pi/2):
    normalizer .compact (Real.tan θ:ℂ)=Real.cos θ := by
  have hp:=central_cos_pos θ hθ hθ'
  have ht:=Real.tan_nonneg_of_nonneg_of_le_pi_div_two hθ hθ'.le
  have hn:=normalizer_sq .compact (Real.tan θ:ℂ) (admissible_compact _)
  simp only [signR_compact,neg_one_mul,sub_neg_eq_add,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht] at hn
  have he:Real.cos θ^2*(1+Real.tan θ^2)=1 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hp.ne']
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hs:normalizer .compact (Real.tan θ:ℂ)^2=Real.cos θ^2 :=
    mul_right_cancel₀ (by positivity : 1+Real.tan θ^2≠0) (hn.trans he.symm)
  exact (sq_eq_sq₀ (normalizer_pos _ _ (admissible_compact _)).le hp.le).mp hs

lemma transfer_tan (k:ℤ)(θ:ℝ)(hθ:0≤θ)(hθ':θ<Real.pi/2):
    transfer .compact k (Real.tan θ:ℂ)=
      ⟨scalar (Real.cos θ:ℂ),mono k (Real.sin θ:ℂ)⟩ := by
  have hc:=central_cos_pos θ hθ hθ'
  have hm:Real.cos θ*Real.tan θ=Real.sin θ := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hc.ne']
  apply loop_ext
  · change scalar (normalizer .compact (Real.tan θ:ℂ):ℂ)=scalar (Real.cos θ:ℂ)
    rw [normalizer_tan θ hθ hθ']
  · simp only [transfer,normalizer_tan θ hθ hθ']
    rw [←Complex.ofReal_mul,hm]

def centralList (p:ℕ)(θ:ℝ)(n:ℕ):List (ℤ × ℂ):=
  (List.range n).map fun j:ℕ=>((j:ℤ)*(p:ℤ),(Real.tan θ:ℂ))
def centralPair (p:ℕ)(θ:ℝ)(n:ℕ):LoopPair:=finiteProduct .compact (centralList p θ n)

lemma centralList_succ (p:ℕ)(θ:ℝ)(n:ℕ):
    centralList p θ (n+1)=centralList p θ n++[((n:ℤ)*(p:ℤ),(Real.tan θ:ℂ))] := by
  simp [centralList,List.range_succ,List.map_append]

@[simp] lemma centralPair_zero (p:ℕ)(θ:ℝ):centralPair p θ 0=pairOne:=by simp [centralPair,centralList]
lemma centralPair_succ (p:ℕ)(θ:ℝ)(n:ℕ):
    centralPair p θ (n+1)=pairMul .compact (centralPair p θ n)
      (transfer .compact ((n:ℤ)*(p:ℤ)) (Real.tan θ:ℂ)) := by
  unfold centralPair
  rw [centralList_succ,finiteProduct_append,finiteProduct_single]

lemma centralList_order (p:ℕ)(hp:0<p)(θ:ℝ)(n:ℕ):OrderedL (centralList p θ n) := by
  unfold OrderedL centralList
  rw [List.pairwise_map]
  apply List.pairwise_lt_range.imp
  intro a b h
  change (a:ℤ)*(p:ℤ)<(b:ℤ)*(p:ℤ)
  exact mul_lt_mul_of_pos_right (by exact_mod_cast h) (by exact_mod_cast hp)

lemma central_mem (p:ℕ)(θ:ℝ)(n:ℕ)(x:ℤ × ℂ)(hx:x∈centralList p θ n):
    ∃ j:ℕ,j<n ∧ x.1=(j:ℤ)*(p:ℤ) ∧ x.2=(Real.tan θ:ℂ) := by
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
  exact ⟨j,List.mem_range.mp hj,rfl,rfl⟩

def centralA (p:ℕ)(θ:ℝ)(n:ℕ):Laurent:=(centralPair p θ n).a

/-- Shift back the largest physical b exponent, making both components
analytic in the reciprocal coordinate throughout the recursion. -/
def centralC (p:ℕ)(θ:ℝ)(n:ℕ):Laurent:=
  shift (-((n:ℤ)-1)*(p:ℤ)) (centralPair p θ n).b

@[simp] lemma centralA_zero (p:ℕ)(θ:ℝ):centralA p θ 0=1:=by simp [centralA,pairOne]
@[simp] lemma centralC_zero (p:ℕ)(θ:ℝ):centralC p θ 0=0:=by simp [centralC,pairOne,shift]

lemma centralC_shift (p:ℕ)(θ:ℝ)(n:ℕ):
    shift (-(p:ℤ)) (centralC p θ n)=shift (-(n:ℤ)*(p:ℤ)) (centralPair p θ n).b := by
  unfold centralC
  rw [shift_add]
  congr 2
  ring

/-- Literal diagonal recurrence of the true ordered compact product. -/
theorem centralA_succ (p:ℕ)(θ:ℝ)(hθ:0≤θ)(hθ':θ<Real.pi/2)(n:ℕ):
    centralA p θ (n+1)=scalar (Real.cos θ:ℂ)*centralA p θ n-
      scalar (Real.sin θ:ℂ)*shift (-(p:ℤ)) (centralC p θ n) := by
  rw [centralC_shift]
  unfold centralA
  rw [centralPair_succ,transfer_tan _ θ hθ hθ']
  change (centralPair p θ n).a*scalar (Real.cos θ:ℂ)+
    signL .compact*(centralPair p θ n).b*reflect (mono ((n:ℤ)*(p:ℤ)) (Real.sin θ:ℂ))=_
  rw [signL_compact,reflect_mono,show star (Real.sin θ:ℂ)=(Real.sin θ:ℂ) by exact Complex.conj_ofReal _,neg_mul]
  have hm:mono (-((n:ℤ)*(p:ℤ))) (Real.sin θ:ℂ)=
      scalar (Real.sin θ:ℂ)*mono (-(n:ℤ)*(p:ℤ)) 1:=by simp [scalar,neg_mul]
  rw [hm]
  unfold shift
  ring

/-- Literal shifted off-diagonal recurrence, including zero inputs. -/
theorem centralC_succ (p:ℕ)(θ:ℝ)(hθ:0≤θ)(hθ':θ<Real.pi/2)(n:ℕ):
    centralC p θ (n+1)=scalar (Real.sin θ:ℂ)*centralA p θ n+
      scalar (Real.cos θ:ℂ)*shift (-(p:ℤ)) (centralC p θ n) := by
  rw [centralC_shift]
  unfold centralC centralA
  rw [centralPair_succ,transfer_tan _ θ hθ hθ']
  change shift (-(((n+1:ℕ):ℤ)-1)*(p:ℤ))
      ((centralPair p θ n).a*mono ((n:ℤ)*(p:ℤ)) (Real.sin θ:ℂ)+
        (centralPair p θ n).b*reflect (scalar (Real.cos θ:ℂ)))=_
  rw [reflect_scalar,show star (Real.cos θ:ℂ)=(Real.cos θ:ℂ) by exact Complex.conj_ofReal _]
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  unfold shift
  have hm:mono (-(n:ℤ)*(p:ℤ)) 1*mono ((n:ℤ)*(p:ℤ)) (Real.sin θ:ℂ)=scalar (Real.sin θ:ℂ):=by
    rw [mono_mul_mono,one_mul,show -(n:ℤ)*(p:ℤ)+(n:ℤ)*(p:ℤ)=0 by ring]
    rfl
  calc
    _ = (centralPair p θ n).a*
          (mono (-(n:ℤ)*(p:ℤ)) 1*mono ((n:ℤ)*(p:ℤ)) (Real.sin θ:ℂ))+
        scalar (Real.cos θ:ℂ)*(mono (-(n:ℤ)*(p:ℤ)) 1*(centralPair p θ n).b) := by ring
    _ = _ := by rw [hm];ring

def GridNeg (p L:ℕ)(P:Laurent):Prop:=
  HasSupport P (fun k=>∃ j:ℤ, -(L:ℤ)≤j ∧ j≤0 ∧ k=j*(p:ℤ))
def GridSupport (p L:ℕ)(P:Laurent):Prop:=
  HasSupport P (fun k=>∃ j:ℤ,k=j*(p:ℤ) ∧ j.natAbs≤L)

lemma gridNeg_nonpos {p L:ℕ}{P:Laurent}(h:GridNeg p L P):HasSupport P (fun k=>k≤0) := by
  intro k hk
  obtain ⟨j,h₁,h₂,rfl⟩:=h k hk
  exact mul_nonpos_of_nonpos_of_nonneg h₂ (by positivity)

lemma gridNeg_extend {p L:ℕ}{P:Laurent}(h:GridNeg p L P):GridNeg p (L+1) P := by
  intro k hk
  obtain ⟨j,h₁,h₂,h₃⟩:=h k hk
  exact ⟨j,by push_cast;omega,h₂,h₃⟩

lemma gridNeg_shift {p L:ℕ}{P:Laurent}(h:GridNeg p L P):
    GridNeg p (L+1) (shift (-(p:ℤ)) P) := by
  intro k hk
  obtain ⟨j,h₁,h₂,h₃⟩:=support_shift h (-(p:ℤ)) k hk
  refine ⟨j-1,by push_cast;omega,by omega,?_⟩
  linarith [show (j-1)*(p:ℤ)=j*(p:ℤ)-(p:ℤ) by ring]

lemma central_gridNeg (p:ℕ)(θ:ℝ)(hθ:0≤θ)(hθ':θ<Real.pi/2)(n:ℕ):
    GridNeg p n (centralA p θ n) ∧ GridNeg p n (centralC p θ n) := by
  induction n with
  | zero =>
    rw [centralA_zero,centralC_zero]
    exact ⟨support_one _ ⟨0,by simp,by simp,by simp⟩,support_zero _⟩
  | succ n ih =>
    obtain ⟨ha,hc⟩:=ih
    have h₁:=gridNeg_extend ha
    have h₂:=gridNeg_shift hc
    rw [centralA_succ p θ hθ hθ',centralC_succ p θ hθ hθ']
    exact ⟨support_sub (support_scalar_mul h₁ _) (support_scalar_mul h₂ _),
      support_add (support_scalar_mul h₁ _) (support_scalar_mul h₂ _)⟩

theorem central_grid (p:ℕ)(θ:ℝ)(hθ:0≤θ)(hθ':θ<Real.pi/2)(n:ℕ):
    GridSupport p n (centralPair p θ n).a ∧ GridSupport p n (centralPair p θ n).b := by
  have ⟨ha,hc⟩:=central_gridNeg p θ hθ hθ' n
  constructor
  · intro k hk
    obtain ⟨j,h₁,h₂,h₃⟩:=ha k hk
    exact ⟨j,h₃,by omega⟩
  · cases n with
    | zero => rw [centralPair_zero];exact support_zero _
    | succ n =>
      have hrev:shift ((((n+1:ℕ):ℤ)-1)*(p:ℤ)) (centralC p θ (n+1))=(centralPair p θ (n+1)).b := by
        unfold centralC
        rw [shift_add,show ((((n+1:ℕ):ℤ)-1)*(p:ℤ))+(-(((n+1:ℕ):ℤ)-1)*(p:ℤ))=0 by ring,shift_zero]
      rw [←hrev]
      intro k hk
      obtain ⟨j,h₁,h₂,h₃⟩:=support_shift hc _ k hk
      refine ⟨j+(n:ℤ),?_,by push_cast at *;omega⟩
      push_cast at h₃
      linarith [show (j+(n:ℤ))*(p:ℤ)=j*(p:ℤ)+(n:ℤ)*(p:ℤ) by ring]

#print axioms transfer_tan
#print axioms centralA_succ
#print axioms centralC_succ
#print axioms central_grid
end BaxterNLFT
end
