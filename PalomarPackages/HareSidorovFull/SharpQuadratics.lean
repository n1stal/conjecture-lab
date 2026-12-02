module

public import PisotDefs
public import Mathlib.Algebra.Polynomial.SpecificDegree

@[expose] public section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

set_option maxHeartbeats 0
open Polynomial
namespace PisotSharp
noncomputable section

private def quad (M K : ℤ) : ℤ[X] := X^2 - C M * X + C K

private lemma quad_coeff (M K : ℤ) : (quad M K).coeff 2 = 1 := by
  unfold quad
  rw [coeff_add,coeff_sub,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C]
  norm_num

private lemma quad_degree (M K : ℤ) : (quad M K).natDegree = 2 := by
  apply le_antisymm
  · calc
      _ ≤ max (X^2-C M*X : ℤ[X]).natDegree (C K).natDegree := natDegree_add_le _ _
      _ ≤ 2 := by
        have h := natDegree_sub_le (X^2 : ℤ[X]) (C M*X)
        have h2 : (C M*(X : ℤ[X])).natDegree ≤ (C M).natDegree + (X : ℤ[X]).natDegree := natDegree_mul_le
        simp only [natDegree_C,natDegree_X,zero_add,natDegree_pow,mul_one] at h h2 ⊢
        exact max_le (h.trans (max_le (by omega) (h2.trans (by omega)))) (by norm_num)
  · exact le_natDegree_of_ne_zero (by rw [quad_coeff]; norm_num)

private lemma quad_monic (M K : ℤ) : (quad M K).Monic := by
  rw [Monic, leadingCoeff,quad_degree,quad_coeff]

private theorem quad_irred (M K : ℤ) (hK : K=1 ∨ K= -1)
  (hplus : 1-M+K ≠ 0) (hminus : 1+M+K ≠ 0) :
  Irreducible ((quad M K).map (algebraMap ℤ ℚ)) := by
  let P := (quad M K).map (algebraMap ℤ ℚ)
  have hM := (quad_monic M K).map (algebraMap ℤ ℚ)
  have hd : P.natDegree = 2 := by
    rw [show P = (quad M K).map (algebraMap ℤ ℚ) from rfl,
        natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ),quad_degree]
  rw [hM.irreducible_iff_roots_eq_zero_of_degree_le_three (by simpa [P] using hd.ge) (by simpa [P] using hd.le.trans (by decide : (2:ℕ)≤3))]
  apply (roots_eq_zero_iff_not_isRoot hM.ne_zero).mpr
  intro x hx
  have hx' : aeval x (quad M K) = 0 := by simpa [aeval_def,eval_map,P] using hx
  obtain ⟨n,rfl,hnd⟩ := exists_integer_of_is_root_of_monic (quad_monic M K) hx'
  have hn : n ∣ K := by simpa [quad,coeff_add,coeff_sub,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C] using hnd
  obtain ⟨b,hb⟩ := hn
  have hn1 : n=1 ∨ n= -1 := by
    rcases hK with H|H
    · apply Int.eq_one_or_neg_one_of_mul_eq_one (v:=b); omega
    · apply Int.eq_one_or_neg_one_of_mul_eq_one (v:=-b)
      rw [mul_neg,←hb,H]; norm_num
  have hq : (n:ℚ)^2-(M:ℚ)*(n:ℚ)+(K:ℚ)=0 := by simpa [quad] using hx
  have hq' : n^2-M*n+K=0 := by exact_mod_cast hq
  rcases hn1 with rfl|rfl
  · apply hplus; simpa using hq'
  · apply hminus; simpa using hq'

private theorem quad_pisot (M K : ℤ) (q r : ℝ)
  (hK : K=1 ∨ K= -1) (hplus : 1-M+K ≠ 0) (hminus : 1+M+K ≠ 0)
  (hq : 1<q) (hr : |r|<1) (hsum : q+r = M) (hprod : q*r = K) :
  OMA.S_arxiv_2010_01511.IsPisot q ∧ Polynomial.aeval (r:ℂ) (minpoly ℚ q)=0 := by
  have heval : aeval q (quad M K)=0 := by
    simp [quad]
    rw [←hsum,←hprod]
    ring
  have hint : IsIntegral ℤ q := ⟨quad M K,quad_monic M K,heval⟩
  let P := (quad M K).map (algebraMap ℤ ℚ)
  have hEval : aeval q P = 0 := by
    simp [P,quad]
    rw [←hsum,←hprod]
    ring
  have hp : Irreducible P := quad_irred M K hK hplus hminus
  have hmon := (quad_monic M K).map (algebraMap ℤ ℚ)
  have hmin : minpoly ℚ q = P := by
    exact (minpoly.eq_of_irreducible_of_monic hp hEval hmon).symm
  have hroot (z:ℂ) (hz : aeval z (minpoly ℚ q)=0) : z=(q:ℂ) ∨ z=(r:ℂ) := by
    rw [hmin] at hz
    simp [P,quad] at hz
    have hsum' : (q:ℂ)+(r:ℂ)=(M:ℂ) := by exact_mod_cast hsum
    have hprod' : (q:ℂ)*(r:ℂ)=(K:ℂ) := by exact_mod_cast hprod
    rw [←hsum',←hprod'] at hz
    have h : (z-(q:ℂ))*(z-(r:ℂ))=0 := by linear_combination hz
    rcases mul_eq_zero.mp h with h|h <;> [left;right] <;> exact sub_eq_zero.mp h
  refine ⟨⟨hq,hint,?_⟩,?_⟩
  · intro z hz hneq
    have hz' := (hroot z hz).resolve_left hneq
    rw [hz',Complex.norm_real,Real.norm_eq_abs]
    exact hr
  · rw [hmin]
    simp [P,quad]
    have hsum' : (q:ℂ)+(r:ℂ)=(M:ℂ) := by exact_mod_cast hsum
    have hprod' : (q:ℂ)*(r:ℂ)=(K:ℂ) := by exact_mod_cast hprod
    rw [←hsum',←hprod']
    ring


theorem golden_tight :
    ∃ q : ℝ, OMA.S_arxiv_2010_01511.IsPisot q ∧ 1<q ∧ q<2 ∧
      ∃ z : ℂ, Polynomial.aeval z (minpoly ℚ q)=0 ∧
        ‖z‖ = (Real.sqrt 5 - 1)/2 := by
  let s := Real.sqrt 5
  let q := (1+s)/2
  let r := (1-s)/2
  have hs : s^2 = 5 := Real.sq_sqrt (by norm_num)
  have hsn : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : 1 < s := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ s+1 by linarith)]
  have hs3 : s < 3 := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ s+3 by linarith)]
  have hq1 : 1<q := by dsimp [q]; linarith
  have hq2 : q<2 := by dsimp [q]; linarith
  have hr : r < 0 := by dsimp [r]; linarith
  have hR : |r| < 1 := by rw [abs_of_neg hr]; dsimp [r]; linarith
  have hsum : q+r=(1:ℤ) := by dsimp [q,r]; push_cast; ring
  have hprod : q*r=(-1:ℤ) := by dsimp [q,r]; push_cast; nlinarith
  obtain ⟨hpis,hrz⟩ := quad_pisot 1 (-1) q r (by decide) (by decide) (by decide) hq1 hR hsum hprod
  refine ⟨q,hpis,hq1,hq2,(r:ℂ),hrz,?_⟩
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_neg hr]
  dsimp [r,s]
  ring

theorem high_tight (m : ℕ) (hm : 3 ≤ m) :
    ∃ q : ℝ, OMA.S_arxiv_2010_01511.IsPisot q ∧ (m:ℝ)<q ∧ q<(m:ℝ)+1 ∧
      ∃ z : ℂ, Polynomial.aeval z (minpoly ℚ q)=0 ∧
        ‖z‖ = ((m:ℝ)+1-Real.sqrt ((m:ℝ)^2+2*m-3))/2 := by
  let M : ℤ := (m:ℤ)+1
  let S : ℝ := Real.sqrt ((m:ℝ)^2+2*m-3)
  let q := ((m:ℝ)+1+S)/2
  let r := ((m:ℝ)+1-S)/2
  have hmR : (3:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hs : S^2 = (m:ℝ)^2+2*m-3 := by
    dsimp [S]
    exact Real.sq_sqrt (by nlinarith)
  have hsn : 0≤S := Real.sqrt_nonneg _
  have hs1 : (m:ℝ)-1<S := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0≤(m:ℝ)-1+S by linarith)]
  have hs2 : S<(m:ℝ)+1 := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0≤(m:ℝ)+1+S by linarith)]
  have hq1 : (m:ℝ)<q := by dsimp [q]; linarith
  have hq2 : q<(m:ℝ)+1 := by dsimp [q]; linarith
  have hr : 0<r := by dsimp [r]; linarith
  have hR : |r|<1 := by rw [abs_of_pos hr]; dsimp [r]; linarith
  have hsum : q+r=M := by dsimp [q,r,M]; push_cast; ring
  have hprod : q*r=(1:ℤ) := by dsimp [q,r]; push_cast; nlinarith
  have hmZ : (3:ℤ) ≤ (m:ℤ) := by exact_mod_cast hm
  have hplus : 1-M+1 ≠ 0 := by dsimp [M]; omega
  have hminus : 1+M+1 ≠ 0 := by dsimp [M]; omega
  obtain ⟨hp,hrz⟩ := quad_pisot M 1 q r (by decide) hplus hminus (by linarith) hR hsum hprod
  exact ⟨q,hp,hq1,hq2,(r:ℂ),hrz,by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]⟩

end
end PisotSharp
