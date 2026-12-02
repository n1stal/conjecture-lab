module
public import QCGaps
public import QCSuffix
public import QCRatIdentity
public import Mathlib.Data.Fintype.Perm
@[expose] public section
open Finset Function Polynomial
namespace QC
set_option linter.unusedSectionVars false
variable {V E:Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

noncomputable def stableGap (q:ℝ) (w:V→ℕ) (uv:E→Edge V) (A:Finset E) : ℝ :=
  ∑ σ:Perm V, q^(gapOffset w σ (representative uv A σ)) *
      ∏ i:Fin (Fintype.card V),(1-q^(suffixWeight w σ i))⁻¹

theorem stable_gap_small (q:ℝ) (hq:0<q) (hql:q<1) (w:V→ℕ) (hw:∀v,0<w v)
    (uv:E→Edge V) (A:Finset E) (hn:∀e∈A,(uv e).1≠(uv e).2) :
    stableIE q w uv A = stableGap q w uv A := by
  classical
  rw [stableIE_tsum q hq hql w hw uv A]
  have hS : (∑' f:V→ℕ, if Proper uv A f then q^(weightSum w f) else 0) =
      ∑' f:{f:V→ℕ // Proper uv A f}, q^(weightSum w f.val) := by
    calc
      _ = ∑' f:V→ℕ, ({f:V→ℕ | Proper uv A f}:Set (V→ℕ)).indicator
          (fun f=>q^(weightSum w f)) f := by
        apply tsum_congr
        intro f
        by_cases h:Proper uv A f <;> simp [Set.indicator,h]
      _ = _ := (_root_.tsum_subtype {f:V→ℕ | Proper uv A f}
          (fun f=>q^(weightSum w f))).symm
  rw [hS]
  let e:=properGapEquiv uv A hn
  rw [← e.symm.tsum_eq]
  have hsum : Summable (fun p : Perm V × (Fin (Fintype.card V)→ℕ) =>
      q^(weightSum w ((e.symm p).val))) := by
    have hs := (geometric_all q hq hql w hw).summable.subtype (fun f:V→ℕ => Proper uv A f)
    exact e.symm.summable_iff.mpr hs
  rw [hsum.tsum_prod, tsum_fintype]
  unfold stableGap
  apply sum_congr rfl
  intro σ _
  have he : ∀ g : Fin (Fintype.card V)→ℕ,
      weightSum w ((e.symm (σ,g)).val) =
      gapOffset w σ (representative uv A σ) + weightSum (suffixWeight w σ) g :=
    fun g=>weightSum_gap w σ (representative uv A σ) g
  simp_rw [he,pow_add,tsum_mul_left]
  rw [(geometric_all q hq hql (suffixWeight w σ) (suffix_pos w hw σ)).tsum_eq]

theorem one_sub_pow_ne_zero (q:ℝ) (hq:0<q) (hqn:q≠1) (m:ℕ) (hm:0<m) :
    1-q^m≠0 := by
  rcases lt_or_gt_of_ne hqn with hlt|hgt
  · exact sub_ne_zero.mpr (ne_of_gt (pow_lt_one₀ hq.le hlt (by omega)))
  · exact sub_ne_zero.mpr (ne_of_lt (one_lt_pow₀ hgt (by omega)))

theorem stable_gap_all (q:ℝ) (hq:0<q) (hqn:q≠1) (w:V→ℕ) (hw:∀v,0<w v)
    (uv:E→Edge V) (A:Finset E) (hn:∀e∈A,(uv e).1≠(uv e).2) :
    stableIE q w uv A = stableGap q w uv A := by
  classical
  let I:= {R:Finset E // R∈A.powerset}
  let p : I→ℝ[X] := fun R=>C ((-1:ℝ)^R.val.card)
  let d : I→ℝ[X] := fun R => ∏ a : PartType (edgeClass uv R.val), (1 - X^(classWeight w (edgeClass uv R.val) a))
  let r : Perm V→ℝ[X] := fun σ=>X^(gapOffset w σ (representative uv A σ))
  let s : Perm V→ℝ[X] := fun σ => ∏ i : Fin (Fintype.card V), (1 - X^(suffixWeight w σ i))
  have hIE : ∀ t:ℝ, (∑ R:I,(p R).eval t/(d R).eval t)=stableIE t w uv A := by
    intro t
    unfold stableIE
    change ∑ R∈A.powerset.attach, (p R).eval t/(d R).eval t = _
    simp only [p,d,eval_C,eval_prod,eval_sub,eval_one,eval_pow,eval_X,div_eq_mul_inv,
      ← prod_inv_distrib]
    exact sum_attach A.powerset (fun R => (-1:ℝ)^R.card * ∏ a:PartType (edgeClass uv R),(1-t^(classWeight w (edgeClass uv R) a))⁻¹)
  have hG : ∀ t:ℝ, (∑ σ:Perm V,(r σ).eval t/(s σ).eval t)=stableGap t w uv A := by
    intro t
    simp only [r,s,stableGap,eval_pow,eval_X,eval_prod,eval_sub,eval_one,div_eq_mul_inv,← prod_inv_distrib]
  have hd : ∀ t:ℝ,0<t→t≠1→∀ R:I,(d R).eval t≠0 := by
    intro t ht htn R
    simp only [d,eval_prod,eval_sub,eval_one,eval_pow,eval_X]
    exact prod_ne_zero_iff.mpr (fun a _=>one_sub_pow_ne_zero t ht htn _
      (classWeight_pos w hw _ a))
  have hs : ∀ t:ℝ,0<t→t≠1→∀ σ:Perm V,(s σ).eval t≠0 := by
    intro t ht htn σ
    simp only [s,eval_prod,eval_sub,eval_one,eval_pow,eval_X]
    exact prod_ne_zero_iff.mpr (fun i _ =>one_sub_pow_ne_zero t ht htn _
      (suffix_pos w hw σ i))
  have h := rational_sum_extend p d r s (by
    intro t ht htl
    refine ⟨hd t ht (ne_of_lt htl),hs t ht (ne_of_lt htl),?_⟩
    rw [hIE,hG]
    exact stable_gap_small t ht htl w hw uv A hn) q (hd q hq hqn) (hs q hq hqn)
  exact (hIE q).symm.trans (h.trans (hG q))
end QC
