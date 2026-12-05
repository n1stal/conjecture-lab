module
public import EG1979Base

@[expose] public section
noncomputable section
namespace ErdosGraham1979
open Finset Filter
open scoped Topology

/-- Exact finite-prefix recurrence: the excluded integers are precisely
three times the included integers in the prefix of length floor(N/3). -/
theorem count_evenThree_compl_eq (N : ℕ) :
    count evenThreeᶜ N = count evenThree (N/3) := by
  classical
  unfold count
  have h : (Finset.Icc 1 N).filter (fun n => n ∈ evenThreeᶜ) =
      ((Finset.Icc 1 (N/3)).filter (fun n => n ∈ evenThree)).image (fun n => 3*n) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_compl_iff, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn,hN⟩,hnot⟩
      obtain ⟨k,hk⟩ := not_evenThree_dvd (by omega) hnot
      subst n
      have hkpos : 0 < k := by omega
      refine ⟨k,⟨⟨by omega,by omega⟩,?_⟩,rfl⟩
      by_contra hbad
      exact hnot ((evenThree_triple_iff hkpos).2 hbad)
    · rintro ⟨k,⟨⟨hk,hN⟩,heven⟩,rfl⟩
      have hkpos : 0 < k := by omega
      refine ⟨⟨by omega,by omega⟩,?_⟩
      exact fun h3 => (evenThree_triple_iff hkpos).1 h3 heven
  have hi : Function.Injective (fun n : ℕ => 3*n) := by
    intro x y hxy
    change 3*x=3*y at hxy
    omega
  convert (congrArg Finset.card h).trans
    (Finset.card_image_of_injective _ hi) using 1;
    congr 1; ext n; simp only [Finset.mem_filter]

theorem count_evenThree_rec (N : ℕ) :
    count evenThree N + count evenThree (N/3) = N := by
  rw [← count_evenThree_compl_eq N]
  exact count_compl_add evenThree N

def countError (N : ℕ) : ℝ := (count evenThree N:ℝ) - (3/4:ℝ)*(N:ℝ)

theorem countError_rec (N : ℕ) :
    countError N + countError (N/3) = ((N%3:ℕ):ℝ)/4 := by
  have hc : (count evenThree N:ℝ)+(count evenThree (N/3):ℝ)=(N:ℝ) := by
    exact_mod_cast count_evenThree_rec N
  have hm : ((N%3:ℕ):ℝ)+3*((N/3:ℕ):ℝ)=(N:ℝ) := by
    exact_mod_cast Nat.mod_add_div N 3
  unfold countError
  linarith

theorem countError_abs_le (N : ℕ) : |countError N| ≤ (N:ℝ) := by
  have hc : (count evenThree N:ℝ) ≤ (N:ℝ) := by exact_mod_cast count_le evenThree N
  have hc0 : (0:ℝ) ≤ (count evenThree N:ℝ) := by positivity
  have hN : (0:ℝ) ≤ (N:ℝ) := by positivity
  unfold countError
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The error grows sublinearly, using the exact recurrence rather than
assuming that a countable union of density classes has its expected sum. -/
theorem countError_bound {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    |countError N| ≤ ε*(N:ℝ)+1/ε := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases hsmall : (N:ℝ) < 1/ε
    · have h := countError_abs_le N
      have hm : 0 ≤ ε*(N:ℝ) := by positivity
      linarith
    · have hlarge : 1 ≤ ε*(N:ℝ) := by
        have hl := (div_le_iff₀ hε).mp (le_of_not_gt hsmall)
        simpa only [mul_comm] using hl
      have hNp : 0 < N := by
        by_contra hz
        have hzero : N=0 := by omega
        norm_num [hzero] at hlarge
      have hdiv : N/3 < N := Nat.div_lt_self hNp (by norm_num)
      have hpre := ih (N/3) hdiv
      have hmod : |((N%3:ℕ):ℝ)/4| ≤ (1/2:ℝ) := by
        rw [abs_of_nonneg (by positivity)]
        have hm : ((N%3:ℕ):ℝ) ≤ 2 := by
          exact_mod_cast (show N%3 ≤ 2 by omega)
        linarith
      have hfloor : 3*((N/3:ℕ):ℝ) ≤ (N:ℝ) := by
        exact_mod_cast (show 3*(N/3) ≤ N by omega)
      have hmul := mul_le_mul_of_nonneg_left hfloor hε.le
      have hrec := countError_rec N
      calc
        |countError N| = |((N%3:ℕ):ℝ)/4-countError (N/3)| := by
          congr 1
          linarith
        _ ≤ |((N%3:ℕ):ℝ)/4| + |countError (N/3)| := abs_sub _ _
        _ ≤ (1/2:ℝ)+ε*((N/3:ℕ):ℝ)+1/ε := by linarith only [hmod,hpre]
        _ ≤ _ := by nlinarith only [hmul,hlarge]

theorem evenThree_density_tendsto :
    Tendsto (density evenThree) atTop (𝓝 (3/4:ℝ)) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  have he : 0 < ε/2 := by positivity
  obtain ⟨M,hM⟩ := exists_nat_gt ((1/(ε/2))/(ε/2))
  refine ⟨max M 1,fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hnp : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hnM : (M:ℝ) ≤ (n:ℝ) := by exact_mod_cast (le_max_left M 1).trans hn
  have htail : 1/(ε/2) < (ε/2)*(n:ℝ) := by
    have h := (div_lt_iff₀ he).mp (hM.trans_le hnM)
    simpa only [mul_comm] using h
  have herr := countError_bound he n
  have hEq : density evenThree n - (3/4:ℝ) = countError n/(n:ℝ) := by
    unfold density countError
    field_simp [hnp.ne']
  rw [Real.dist_eq,hEq,abs_div,abs_of_nonneg hnp.le]
  apply (div_lt_iff₀ hnp).2
  linarith

end ErdosGraham1979
