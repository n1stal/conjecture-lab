module

public import NLFTWienerMaps
public import Mathlib.Analysis.Normed.Group.InfiniteSum

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators Topology
open UniformSpace
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

/-- All completed coefficients determine the point.  The proof uses
actual finite-support approximation in the defining norm, not Fourier
uniqueness for an abstract completion assumed as a premise. -/
lemma wcoef_all_zero (x:Wiener)(h:∀ k:ℤ,wcoef x k=0):x=0 := by
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply wiener_le_of_all_near
  intro ε hε
  obtain ⟨p,hp⟩:=exists_wEmb_near x (show 0<ε/2 by linarith)
  have he:Wnorm p=∑ k ∈ supp p,‖wcoef (x-wEmb p) k‖ := by
    unfold Wnorm
    apply Finset.sum_congr rfl
    intro k hk
    rw [wcoef_sub,wcoef_emb,h k,zero_sub,norm_neg]
  have hq:=wcoef_sum_norm_le (x-wEmb p) (supp p)
  rw [←he] at hq
  have ht:=norm_sub_norm_le x (wEmb p)
  rw [norm_wEmb] at ht
  linarith

@[ext] theorem wcoef_ext {x y:Wiener}(h:∀ k:ℤ,wcoef x k=wcoef y k):x=y := by
  apply sub_eq_zero.mp
  apply wcoef_all_zero
  intro k
  rw [wcoef_sub,h k,sub_self]

lemma wcoef_summable_norm (x:Wiener):Summable (fun k:ℤ=>‖wcoef x k‖) :=
  summable_of_sum_le (fun _=>norm_nonneg _) (wcoef_sum_norm_le x)

lemma wcoef_summable (x:Wiener):Summable (fun k:ℤ=>wcoef x k) :=
  (wcoef_summable_norm x).of_norm

lemma wmono_summable (x:Wiener):Summable (fun k:ℤ=>wmono k (wcoef x k)) := by
  apply Summable.of_norm
  simpa only [norm_wmono] using wcoef_summable_norm x

/-- Exact expansion by the individual Fourier monomials in Wiener norm. -/
theorem wmono_tsum (x:Wiener):(∑' k:ℤ,wmono k (wcoef x k))=x := by
  apply wcoef_ext
  intro n
  rw [wcoef_tsum _ (wmono_summable x),tsum_eq_single n]
  · simp
  · intro b hb
    simp [hb]

theorem wmono_hasSum (x:Wiener):HasSum (fun k:ℤ=>wmono k (wcoef x k)) x := by
  have h:=(wmono_summable x).hasSum
  rw [wmono_tsum x] at h
  exact h

/-- The norm is exactly the absolute sum of the actual Fourier coefficients. -/
theorem wiener_norm_tsum (x:Wiener):‖x‖=∑' k:ℤ,‖wcoef x k‖ := by
  apply le_antisymm
  · conv_lhs => rw [←wmono_tsum x]
    have h:Summable fun k:ℤ=>‖wmono k (wcoef x k)‖ := by
      simpa only [norm_wmono] using wcoef_summable_norm x
    simpa only [norm_wmono] using norm_tsum_le_tsum_norm h
  · exact Real.tsum_le_of_sum_le (fun _=>norm_nonneg _) (wcoef_sum_norm_le x)

/-- Every summable coefficient sequence is realized by this completion. -/
theorem wiener_of_summable (f:ℤ→ℂ)(hf:Summable fun k=>‖f k‖):
    ∃ x:Wiener,(∀ k,wcoef x k=f k) ∧ ‖x‖=∑' k,‖f k‖ := by
  have hs:Summable (fun k=>wmono k (f k)) := by
    apply Summable.of_norm
    simpa only [norm_wmono] using hf
  let x:Wiener:=∑' k,wmono k (f k)
  have hcoef:∀ k,wcoef x k=f k := by
    intro k
    dsimp [x]
    rw [wcoef_tsum _ hs,tsum_eq_single k]
    · simp
    · intro j hj
      simp [hj]
  refine ⟨x,hcoef,?_⟩
  simp_rw [wiener_norm_tsum x,hcoef]

@[simp] lemma wcoef_mono_mul (k n:ℤ)(c:ℂ)(y:Wiener):
    wcoef (wmono k c*y) n=c*wcoef y (n-k) := by
  refine UniformSpace.Completion.induction_on y ?_ ?_
  · exact isClosed_eq ((wcoef_cont n).comp (continuous_const.mul continuous_id))
      (continuous_const.mul (wcoef_cont (n-k)))
  · intro p
    rw [←wEmb_coe p]
    change wcoef (wEmb (mono k c)*wEmb p) n=c*wcoef (wEmb p) (n-k)
    rw [←map_mul wEmb (mono k c) p,wcoef_emb,coef_mono_mul,wcoef_emb]

theorem wcoef_mul_summable_norm (x y:Wiener)(n:ℤ):
    Summable (fun k:ℤ=>‖wcoef x k*wcoef y (n-k)‖) := by
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
      (fun k=>show ‖wcoef x k*wcoef y (n-k)‖≤‖wcoef x k‖*‖y‖ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_wcoef_le y _) (norm_nonneg _))
  exact (wcoef_summable_norm x).mul_right _

/-- Actual completed multiplication has the absolutely convergent
convolution coefficient, extending the same finite multiplication. -/
theorem wcoef_mul (x y:Wiener)(n:ℤ):
    wcoef (x*y) n=∑' k:ℤ,wcoef x k*wcoef y (n-k) := by
  let f:ℤ→Wiener:=fun k=>wmono k (wcoef x k)
  have hs:Summable f:=wmono_summable x
  have ht:(∑' k,f k)=x:=wmono_tsum x
  calc
    _ = wcoef ((∑' k,f k)*y) n:=congrArg (fun p=>wcoef (p*y) n) ht.symm
    _ = wcoef (∑' k,f k*y) n:=congrArg (fun p=>wcoef p n) (hs.tsum_mul_right y).symm
    _ = ∑' k:ℤ,wcoef (f k*y) n:=wcoef_tsum _ (hs.mul_right y) _
    _ = _ := by simp [f]

@[simp] lemma wcoef_mul_mono (x:Wiener)(k n:ℤ)(c:ℂ):
    wcoef (x*wmono k c) n=wcoef x (n-k)*c := by
  rw [mul_comm x,wcoef_mono_mul,mul_comm]

@[simp] lemma wcoef_scalar_mul (c:ℂ)(x:Wiener)(n:ℤ):
    wcoef (wscalar c*x) n=c*wcoef x n := by
  change wcoef (wmono 0 c*x) n=c*wcoef x n
  rw [wcoef_mono_mul,sub_zero]

@[simp] lemma wcoef_mul_scalar (x:Wiener)(c:ℂ)(n:ℤ):
    wcoef (x*wscalar c) n=wcoef x n*c := by
  change wcoef (x*wmono 0 c) n=wcoef x n*c
  rw [wcoef_mul_mono,sub_zero]

/-- The support predicate refers to the true completed coefficients. -/
def WSupport (x:Wiener)(P:ℤ→Prop):Prop := ∀ k:ℤ,¬P k→wcoef x k=0

lemma wSupport_emb (p:Laurent)(P:ℤ→Prop):
    WSupport (wEmb p) P↔HasSupport p P := by
  constructor
  · intro h k hk
    by_contra hn
    exact (mem_supp_iff _ _).mp hk (by simpa only [wcoef_emb] using h k hn)
  · intro h k hk
    rw [wcoef_emb]
    exact coef_zero_of_support h hk

lemma wSupport_closed (P:ℤ→Prop):IsClosed {x:Wiener|WSupport x P} := by
  have he:{x:Wiener|WSupport x P}=⋂ k:ℤ,⋂ _h:¬P k,{x:Wiener|wcoef x k=0} := by
    ext x
    simp [WSupport]
  rw [he]
  exact isClosed_iInter (fun k=>isClosed_iInter fun _=>isClosed_eq (wcoef_cont k) continuous_const)

lemma wSupport_zero (P:ℤ→Prop):WSupport 0 P := by intro k hk;simp

lemma wSupport_one (P:ℤ→Prop)(h:P 0):WSupport 1 P := by
  intro k hk
  have he:(0:ℤ)≠k:=by intro he;exact hk (he ▸ h)
  simp [he]

lemma wSupport_weaken {x:Wiener}{P Q:ℤ→Prop}(h:WSupport x P)(hp:∀ k,P k→Q k):
    WSupport x Q := fun k hk=>h k (fun h'=>hk (hp k h'))

lemma wSupport_add {x y:Wiener}{P:ℤ→Prop}(hx:WSupport x P)(hy:WSupport y P):
    WSupport (x+y) P := by intro k hk;simp [hx k hk,hy k hk]

lemma wSupport_sub {x y:Wiener}{P:ℤ→Prop}(hx:WSupport x P)(hy:WSupport y P):
    WSupport (x-y) P := by intro k hk;simp [hx k hk,hy k hk]

lemma wSupport_neg {x:Wiener}{P:ℤ→Prop}(h:WSupport x P):WSupport (-x) P := by
  intro k hk;simp [h k hk]

lemma wSupport_smul {x:Wiener}{P:ℤ→Prop}(h:WSupport x P)(c:ℂ):WSupport (c • x) P := by
  intro k hk;simp [h k hk]

lemma wSupport_project (P:ℤ→Prop)(x:Wiener):WSupport (wproject P x) P := by
  intro k hk;simp [hk]

lemma wproject_eq_self {x:Wiener}{P:ℤ→Prop}(h:WSupport x P):wproject P x=x := by
  apply wcoef_ext
  intro k
  by_cases hk:P k
  · simp [hk]
  · simp only [wcoef_project,ite_eq_right hk]
    exact (h k hk).symm

lemma wproject_partition (P:ℤ→Prop)(x:Wiener):
    wproject P x+wproject (fun k=>¬P k) x=x := by
  apply wcoef_ext
  intro k
  by_cases hk:P k <;> simp [hk]

lemma wSupport_reflect {x:Wiener}{P:ℤ→Prop}(h:WSupport x P):
    WSupport (wreflect x) (fun k=>P (-k)) := by
  intro k hk;simp [h (-k) hk]

lemma wSupport_mul {x y:Wiener}{P Q R:ℤ→Prop}(hx:WSupport x P)(hy:WSupport y Q)
    (h:∀ i j,P i→Q j→R (i+j)):WSupport (x*y) R := by
  intro n hn
  rw [wcoef_mul]
  have he:∀ i:ℤ,wcoef x i*wcoef y (n-i)=0 := by
    intro i
    by_cases hi:P i
    · have hj:¬Q (n-i) := by
        intro hj
        have hh:i+(n-i)=n:=by omega
        exact hn (hh ▸ h i (n-i) hi hj)
      rw [hy _ hj,mul_zero]
    · rw [hx _ hi,zero_mul]
  simp_rw [he,tsum_zero]

lemma wSupport_pow {x:Wiener}{P:ℤ→Prop}(hx:WSupport x P)(h0:P 0)
    (hadd:∀ i j,P i→P j→P (i+j))(n:ℕ):WSupport (x^n) P := by
  induction n with
  | zero=>simpa using wSupport_one P h0
  | succ n ih=>
     rw [pow_succ]
     exact wSupport_mul ih hx hadd

lemma wSupport_tsum {ι:Type*}{P:ℤ→Prop}(f:ι→Wiener)(hf:Summable f)
    (h:∀ i,WSupport (f i) P):WSupport (∑' i,f i) P := by
  intro k hk
  rw [wcoef_tsum _ hf]
  simp_rw [show ∀ i,wcoef (f i) k=0 from fun i=>h i k hk,tsum_zero]

/-- At a nonpositive frequency support, constant extraction is multiplicative. -/
lemma wcoef_mul_zero_nonpos {x y:Wiener}(hx:WSupport x (fun k=>k≤0))
    (hy:WSupport y (fun k=>k≤0)):
    wcoef (x*y) 0=wcoef x 0*wcoef y 0 := by
  rw [wcoef_mul,tsum_eq_single 0]
  · simp
  · intro j hj
    by_cases h:j≤0
    · have h':¬(0-j≤0) := by omega
      rw [hy _ h',mul_zero]
    · rw [hx _ h,zero_mul]

lemma wcoef_mul_zero_nonneg {x y:Wiener}(hx:WSupport x (fun k=>0≤k))
    (hy:WSupport y (fun k=>0≤k)):
    wcoef (x*y) 0=wcoef x 0*wcoef y 0 := by
  rw [wcoef_mul,tsum_eq_single 0]
  · simp
  · intro j hj
    by_cases h:0≤j
    · have h':¬(0≤0-j) := by omega
      rw [hy _ h',mul_zero]
    · rw [hx _ h,zero_mul]

lemma wcoef_pow_nonpos {x:Wiener}(h:WSupport x (fun k=>k≤0))(n:ℕ):
    wcoef (x^n) 0=(wcoef x 0)^n := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [pow_succ,pow_succ,wcoef_mul_zero_nonpos
      (wSupport_pow h (by decide) (fun i j hi hj=>by omega) n) h,ih]

lemma wcoef_pow_nonneg {x:Wiener}(h:WSupport x (fun k=>0≤k))(n:ℕ):
    wcoef (x^n) 0=(wcoef x 0)^n := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [pow_succ,pow_succ,wcoef_mul_zero_nonneg
      (wSupport_pow h (by decide) (fun i j hi hj=>by omega) n) h,ih]

/-- Finite support recovers a genuine finite Laurent polynomial. -/
theorem wSupport_finite (x:Wiener)(S:Finset ℤ)(h:WSupport x (fun k=>k∈S)):
    wEmb (∑ k ∈ S,mono k (wcoef x k))=x := by
  apply wcoef_ext
  intro n
  rw [wcoef_emb,coef_sum]
  simp only [coef_mono]
  by_cases hn:n∈S
  · rw [Finset.sum_eq_single n]
    · simp
    · intro j hj hne
      simp [hne]
    · intro h'
      exact (h' hn).elim
  · rw [h n hn]
    apply Finset.sum_eq_zero
    intro j hj
    have hne:j≠n:=fun e=>hn (e ▸ hj)
    simp [hne]

/-- Evaluation is the actual absolutely convergent boundary Fourier series. -/
theorem weval_tsum_coeff (x:Wiener)(z:ℂ)(hz:‖z‖=1):
    weval x z hz=∑' k:ℤ,wcoef x k*z^k := by
  calc
    _ = weval (∑' k:ℤ,wmono k (wcoef x k)) z hz :=
      congrArg (fun p=>weval p z hz) (wmono_tsum x).symm
    _ = _ := by rw [weval_tsum _ (wmono_summable x)];simp

/-- Finite Fourier coefficient estimates pass to the completed circle
data by its uniform bound.  This gives boundary uniqueness. -/
theorem wcoef_le_circle (x:Wiener)(B:ℝ)
    (h:∀ z:ℂ,∀ hz:‖z‖=1,‖weval x z hz‖≤B)(k:ℤ):‖wcoef x k‖≤B := by
  apply wiener_le_of_all_near
  intro ε hε
  obtain ⟨p,hp⟩:=exists_wEmb_near x (show 0<ε/2 by linarith)
  have he:∀ z:ℂ,∀ hz:‖z‖=1,‖evalL p z (norm_one_ne_zero hz)‖≤B+ε/2 := by
    intro z hz
    have h1:=norm_sub_norm_le (weval (wEmb p) z hz) (weval x z hz)
    have h2:=weval_norm_le (x-wEmb p) z hz
    rw [weval_sub,norm_sub_rev] at h2
    rw [weval_emb] at h1 h2
    linarith [h z hz]
  have h3:=coef_le_circle p (B+ε/2) he k
  have h4:=norm_wcoef_le (x-wEmb p) k
  rw [wcoef_sub,wcoef_emb] at h4
  linarith [norm_sub_norm_le (wcoef x k) (coef p k)]

theorem weval_ext {x y:Wiener}(h:∀ z:ℂ,∀ hz:‖z‖=1,weval x z hz=weval y z hz):x=y := by
  apply sub_eq_zero.mp
  apply wcoef_all_zero
  intro k
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply wcoef_le_circle
  intro z hz
  simp [h z hz]

#print axioms wiener_norm_tsum
#print axioms wiener_of_summable
#print axioms wcoef_mul
#print axioms wSupport_finite
#print axioms weval_ext
end BaxterNLFT
end
