module
public import NormingReality
public import NormingAssembly

@[expose] public section
noncomputable section
namespace ErdosDiscreteNorm
open Polynomial Finset Set Function
open scoped BigOperators Matrix

/-- Explicit normalized polynomial witnesses follow directly from the
finite-rank lower bound; no attainment of an abstract operator norm is
assumed. The cutoff and dimension refer to the true polynomial submodule. -/
theorem norming_actual_subspace {N D b : ℕ} (g : ModeKind) (nodes : Fin N → ℝ)
    (X : Submodule ℂ (Polynomial ℂ)) (hXD : X ≤ Polynomial.degreeLT ℂ (D+1))
    (hb : Module.finrank ℂ X = b) (hb0 : 0 < b) (hbN : b ≤ N)
    (hinj : Function.Injective (fun P : X => sampleVec g nodes P)) :
    ∃ P : X, ‖sampleVec g nodes P‖ ≤ 1 ∧ ∃ t : ℝ,
      (1+Real.log (1+(D:ℝ)/((max (D+1-b) (N-b)+1:ℕ):ℝ)))/200 <
        ‖(P:Polynomial ℂ).eval (point g t)‖ := by
  let A : ℝ := 1+Real.log (1+(D:ℝ)/((max (D+1-b) (N-b)+1:ℕ):ℝ))
  let K : ℝ := A/200
  have hA : 0 < A := by
    have hnonneg : 0 ≤ (D:ℝ)/((max (D+1-b) (N-b)+1:ℕ):ℝ) := by positivity
    have hlog : 0 ≤ Real.log (1+(D:ℝ)/((max (D+1-b) (N-b)+1:ℕ):ℝ)) :=
      Real.log_nonneg (by linarith)
    dsimp [A]
    linarith
  change ∃ P : X, ‖sampleVec g nodes P‖ ≤ 1 ∧
    ∃ t : ℝ, K < ‖(P:Polynomial ℂ).eval (point g t)‖
  by_contra h
  have hnorm : NormingBound g nodes X K := by
    intro P t
    let s : ℝ := ‖sampleVec g nodes P‖
    by_cases hs : s = 0
    · have hs' : sampleVec g nodes P = 0 := norm_eq_zero.mp hs
      have hzero : sampleVec g nodes (0:X) = 0 := by
        change sampleLinear g nodes (0:Polynomial ℂ) = 0
        exact map_zero _
      have hP : P = 0 := hinj (hs'.trans hzero.symm)
      rw [hP]
      change ‖(0:Polynomial ℂ).eval (point g t)‖ ≤ K * ‖sampleVec g nodes (0:X)‖
      rw [hzero]
      simp
    · have hspos : 0 < s := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hs)
      let c : ℂ := (s⁻¹:ℝ)
      let Q : X := c • P
      have hc : ‖c‖ = s⁻¹ := Complex.norm_of_nonneg (inv_nonneg.mpr hspos.le)
      have hsample : sampleVec g nodes Q = c • sampleVec g nodes P := by
        change sampleLinear g nodes (↑(c • P) : Polynomial ℂ) =
          c • sampleLinear g nodes (P:Polynomial ℂ)
        exact (sampleLinear g nodes).map_smul c (P:Polynomial ℂ)
      have hQ : ‖sampleVec g nodes Q‖ ≤ 1 := by
        rw [hsample,norm_smul,hc]
        change s⁻¹*s ≤ 1
        rw [inv_mul_cancel₀ hs]
      have hQt : ‖(Q:Polynomial ℂ).eval (point g t)‖ ≤ K :=
        le_of_not_gt (fun hh => h ⟨Q,hQ,t,hh⟩)
      have heval : ‖(Q:Polynomial ℂ).eval (point g t)‖ =
          s⁻¹*‖(P:Polynomial ℂ).eval (point g t)‖ := by
        change ‖(c • (P:Polynomial ℂ)).eval (point g t)‖ = _
        rw [Polynomial.eval_smul,norm_smul,hc]
      rw [heval] at hQt
      have hh := mul_le_mul_of_nonneg_left hQt hspos.le
      rw [← mul_assoc,mul_inv_cancel₀ hs,one_mul] at hh
      simpa only [s,mul_comm] using hh
  have hbound := normingBound_lower g nodes X hXD hb hb0 hbN hinj K hnorm
  change A ≤ 100*K at hbound
  dsimp [K] at hbound
  linarith

/-- Full polynomial space on arbitrary angular nodes representing distinct
actual sites. -/
theorem norming_actual_full {N D : ℕ} (g : ModeKind) (nodes : Fin N → ℝ)
    (hND : D < N) (hnode : Function.Injective (fun i => point g (nodes i))) :
    ∃ P : Polynomial ℂ, P ∈ Polynomial.degreeLT ℂ (D+1) ∧
      (∀ i, ‖P.eval (point g (nodes i))‖ ≤ 1) ∧ ∃ t : ℝ,
      (1+Real.log ((N:ℝ)/((N-D:ℕ):ℝ)))/200 <
        ‖P.eval (point g t)‖ := by
  have hdim := degreeLT_finrank_eq D
  let X := Polynomial.degreeLT ℂ (D+1)
  have hi : Function.Injective (fun P : X => sampleVec g nodes P) :=
    sample_injective_of_distinct g nodes X le_rfl hND hnode
  obtain ⟨P,hP,t,ht⟩ := norming_actual_subspace (b:=D+1) g nodes X
    le_rfl hdim (by omega) (by omega) hi
  have hden : max (D+1-(D+1)) (N-(D+1))+1 = N-D := by omega
  rw [hden] at ht
  have harg : 1+(D:ℝ)/((N-D:ℕ):ℝ) = (N:ℝ)/((N-D:ℕ):ℝ) := by
    rw [Nat.cast_sub hND.le]
    have hND' : (D:ℝ) < N := by exact_mod_cast hND
    have hp : (0:ℝ) < (N:ℝ)-(D:ℝ) := sub_pos.mpr hND'
    field_simp [hp.ne']; ring
  rw [harg] at ht
  refine ⟨P,P.property,?_,t,ht⟩
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mp hP

/-- Literal real interval theorem (Annals of Mathematics 2007, Problem 2).
The witness is an actual real polynomial with the requested degree cutoff
and absolute sampled norm, at an actual point of [-1,1]. -/
theorem rakhmanov2007_interval_lower {N D : ℕ} (hND : D < N)
    (nodes : Fin N → ℝ) (hnode : Function.Injective nodes)
    (hmem : ∀ i, nodes i ∈ Set.Icc (-1) 1) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ D ∧
      (∀ i, |P.eval (nodes i)| ≤ 1) ∧
      ∃ x ∈ Set.Icc (-1:ℝ) 1,
        (1+Real.log ((N:ℝ)/((N-D:ℕ):ℝ)))/200 < |P.eval x| := by
  let a (i : Fin N) := Real.arccos (nodes i)
  have he (i : Fin N) : point .interval (a i) = (nodes i:ℂ) :=
    point_interval_surjective (hmem i)
  have hi : Function.Injective (fun i => point .interval (a i)) := by
    intro i j h
    apply hnode
    change point .interval (a i) = point .interval (a j) at h
    rw [he i,he j] at h
    exact_mod_cast h
  obtain ⟨P,hP,hs,t,ht⟩ := norming_actual_full .interval a hND hi
  have hs' : ∀ i, ‖P.eval (nodes i:ℂ)‖ ≤ 1 := by
    intro i
    simpa only [he i] using hs i
  let x := Real.cos t
  have hx : x ∈ Set.Icc (-1:ℝ) 1 := ⟨Real.neg_one_le_cos t,Real.cos_le_one t⟩
  obtain ⟨Q,hQ,hQs,hQx⟩ := real_polynomial_from_complex nodes P hP hs' x
  refine ⟨Q,hQ,hQs,x,hx,?_⟩
  rw [hQx,abs_of_nonneg (norm_nonneg _)]
  simpa only [point_interval] using ht

/-- Literal arbitrary unit-circle analogue of the Annals 2007 question. -/
theorem rakhmanov2007_circle_lower {N D : ℕ} (hND : D < N)
    (nodes : Fin N → ℂ) (hnode : Function.Injective nodes)
    (hmem : ∀ i, ‖nodes i‖ = 1) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ D ∧
      (∀ i, ‖P.eval (nodes i)‖ ≤ 1) ∧ ∃ z : ℂ, ‖z‖ = 1 ∧
      (1+Real.log ((N:ℝ)/((N-D:ℕ):ℝ)))/200 < ‖P.eval z‖ := by
  let a (i : Fin N) := (nodes i).arg
  have he (i : Fin N) : point .circle (a i) = nodes i :=
    point_circle_surjective (hmem i)
  have hi : Function.Injective (fun i => point .circle (a i)) := by
    intro i j h
    apply hnode
    simpa only [he i,he j] using h
  obtain ⟨P,hP,hs,t,ht⟩ := norming_actual_full .circle a hND hi
  refine ⟨P,natDegree_le_of_degreeLT hP,?_,point .circle t,?_,ht⟩
  · intro i
    simpa only [he i] using hs i
  · rw [point_circle,Complex.norm_exp_ofReal_mul_I]

/-- Relate the dyadic bound in the degree N-1 subspace setting to the
original logarithm log(N/(N-b)), including N-b=1. -/
private theorem log_ratio_le_subspace {N b : ℕ} (hb0 : 0 < b) (hbN : b < N) :
    Real.log ((N:ℝ)/((N-b:ℕ):ℝ)) ≤
      1+Real.log (1+((N-1:ℕ):ℝ)/((N-b+1:ℕ):ℝ)) := by
  let R : ℝ := ((N-b:ℕ):ℝ)
  let A : ℝ := 1+((N-1:ℕ):ℝ)/(R+1)
  have hR : 1 ≤ R := by dsimp [R]; exact_mod_cast (show 1 ≤ N-b by omega)
  have hRp : 0 < R := by linarith
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNp : (N:ℝ) = ((N-1:ℕ):ℝ)+1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one]; ring
  have hA : 0 < A := by dsimp [A]; positivity
  have harg : (N:ℝ)/R ≤ 2*A := by
    calc
      _ = (2*(N:ℝ))/(2*R) := by field_simp [hRp.ne']
      _ ≤ (2*(N:ℝ))/(R+1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ ≤ 2*A := by
        dsimp [A]
        calc
          (2*(N:ℝ))/(R+1) ≤ (2*(R+1+((N-1:ℕ):ℝ)))/(R+1) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ = 2*(1+((N-1:ℕ):ℝ)/(R+1)) := by
            field_simp [show R+1 ≠ 0 by positivity]
  have hlog := Real.log_le_log (div_pos hN hRp) harg
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hA.ne'] at hlog
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  change Real.log ((N:ℝ)/R) ≤
    1+Real.log (1+((N-1:ℕ):ℝ)/((N-b+1:ℕ):ℝ))
  have hcast : ((N-b+1:ℕ):ℝ)=R+1 := by simp [R]
  rw [hcast]
  change Real.log ((N:ℝ)/R) ≤ 1+Real.log A
  linarith

/-- Exact Rakhmanov–Shekhtman (2006) Conjecture 3, with arbitrary distinct
unit-circle nodes rather than only the roots of unity. -/
theorem rakhmanov_shekhtman2006_conjecture3 {N b : ℕ} (hb0 : 0 < b) (hbN : b < N)
    (X : Submodule ℂ (Polynomial ℂ)) (hXN : X ≤ Polynomial.degreeLT ℂ N)
    (hb : Module.finrank ℂ X = b)
    (nodes : Fin N → ℂ) (hnode : Function.Injective nodes)
    (hmem : ∀ i, ‖nodes i‖ = 1) :
    ∃ P : X, (∀ i, ‖(P:Polynomial ℂ).eval (nodes i)‖ ≤ 1) ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧
        Real.log ((N:ℝ)/((N-b:ℕ):ℝ))/200 < ‖(P:Polynomial ℂ).eval z‖ := by
  let D := N-1
  have hd : D+1 = N := by omega
  have hXD : X ≤ Polynomial.degreeLT ℂ (D+1) := hd.symm ▸ hXN
  let a (i : Fin N) := (nodes i).arg
  have he (i : Fin N) : point .circle (a i) = nodes i :=
    point_circle_surjective (hmem i)
  have hinj : Function.Injective (fun i => point .circle (a i)) := by
    intro i j h
    apply hnode
    simpa only [he i,he j] using h
  have hi := sample_injective_of_distinct .circle a X hXD (by omega) hinj
  obtain ⟨P,hP,t,ht⟩ := norming_actual_subspace .circle a X hXD hb hb0 hbN.le hi
  rw [hd,max_self] at ht
  have hlogs := log_ratio_le_subspace hb0 hbN
  have hlogs' : Real.log ((N:ℝ)/((N-b:ℕ):ℝ))/200 ≤
      (1+Real.log (1+(D:ℝ)/((N-b+1:ℕ):ℝ)))/200 := by
    dsimp [D]
    exact div_le_div_of_nonneg_right hlogs (by norm_num)
  refine ⟨P,?_,point .circle t,?_,hlogs'.trans_lt ht⟩
  · intro i
    have hx := (pi_norm_le_iff_of_nonneg zero_le_one).mp hP i
    simpa only [sampleVec,he i] using hx
  · rw [point_circle,Complex.norm_exp_ofReal_mul_I]

/-- Exact degree-<n convention of Rakhmanov–Shekhtman Conjecture 1. -/
theorem rakhmanov_shekhtman2006_conjecture1 {N n : ℕ} (hn : 0 < n) (hnN : n < N)
    (nodes : Fin N → ℂ) (hnode : Function.Injective nodes)
    (hmem : ∀ i, ‖nodes i‖ = 1) :
    ∃ P : Polynomial ℂ, P.degree < (n : WithBot ℕ) ∧
      (∀ i, ‖P.eval (nodes i)‖ ≤ 1) ∧ ∃ z : ℂ, ‖z‖=1 ∧
      Real.log ((N:ℝ)/((N-n:ℕ):ℝ))/200 < ‖P.eval z‖ := by
  have hdim : Module.finrank ℂ (Polynomial.degreeLT ℂ n) = n := by
    cases n with
    | zero => omega
    | succ d => exact degreeLT_finrank_eq d
  obtain ⟨P,hP,z,hz,ht⟩ := rakhmanov_shekhtman2006_conjecture3 hn hnN
    (Polynomial.degreeLT ℂ n) (Polynomial.degreeLT_mono hnN.le) hdim nodes hnode hmem
  exact ⟨P,Polynomial.mem_degreeLT.mp P.property,hP,z,hz,ht⟩

#print axioms rakhmanov2007_interval_lower
#print axioms rakhmanov2007_circle_lower
#print axioms rakhmanov_shekhtman2006_conjecture3
#print axioms rakhmanov_shekhtman2006_conjecture1

end ErdosDiscreteNorm
