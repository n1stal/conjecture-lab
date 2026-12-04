module
public import NLFTDirichlet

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

lemma rotated_sample_norm (z:ℂ)(hz:‖z‖=1)(N j:ℕ):
    ‖z*root N^j‖=1:=by rw [norm_mul,hz,sample_norm,one_mul]

/-- Exact rotated finite coefficient extraction. -/
theorem rotated_grid_extract (p:Laurent)(z:ℂ)(hz:‖z‖=1)(N:ℕ)(hN:N≠0)(k:ℤ)
    (hsep:∀ i∈supp p,(i-k).natAbs<N):
    (∑ j ∈ Finset.range N,evalL p (z*root N^j)
      (norm_one_ne_zero (rotated_sample_norm z hz N j))*(root N^j)^(-k))=
      (N:ℂ)*(coef p k*z^k) := by
  calc
    _ = ∑ i ∈ supp p,(coef p i*z^i)*(∑ j ∈ Finset.range N,(root N^j)^(i-k)) := by
      simp_rw [eval_expand,Finset.sum_mul,mul_zpow]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [show coef p i*(z^i*(root N^j)^i)*(root N^j)^(-k)=
        (coef p i*z^i)*((root N^j)^i*(root N^j)^(-k)) by ring,
        ←zpow_add₀ (norm_one_ne_zero (sample_norm N j))]
      congr 2
    _ = _ := by
      simp_rw [root_sum N hN]
      classical
      rw [Finset.sum_eq_single k]
      · simp [mul_comm]
      · intro i hi hik
        rw [ite_eq_right (no_dvd_small N _ (by omega) (hsep i hi)),mul_zero]
      · intro hk
        rw [coef_eq_zero_of_notMem hk,zero_mul,zero_mul]

lemma nonpos_projection_expand (p:Laurent)(D:ℕ)(h:Band D p):
    project (fun j=>j≤0) p=
      ∑ j ∈ Finset.range (D+1),mono (-(j:ℤ)) (coef p (-(j:ℤ))) := by
  classical
  apply laurent_ext
  intro k
  rw [coef_project,coef_sum]
  simp_rw [coef_mono]
  by_cases hk:-(D:ℤ)≤k ∧ k≤0
  · rw [ite_eq_left hk.2]
    let j:=(-k).toNat
    have hcast:-(j:ℤ)=k:=by dsimp [j];omega
    have hj:j∈Finset.range (D+1):=by
      apply Finset.mem_range.mpr
      dsimp [j]
      omega
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left hcast,hcast]
    · intro i hi hne
      have him:-(i:ℤ)≠k:=by intro H;omega
      rw [ite_eq_right him]
    · intro hn
      exact (hn hj).elim
  · have hs:(∑ j ∈ Finset.range (D+1),if -(j:ℤ)=k then coef p (-(j:ℤ)) else 0)=0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [ite_eq_right (by intro H;apply hk;have:=Finset.mem_range.mp hj;omega)]
    by_cases h0:k≤0
    · rw [ite_eq_left h0,coef_zero_of_support h (by omega),hs]
    · rw [ite_eq_right h0,hs]


lemma projection_eval_sum (p:Laurent)(D:ℕ)(h:Band D p)(z:ℂ)(hz:‖z‖=1):
    evalL (project (fun j=>j≤0) p) z (norm_one_ne_zero hz)=
      ∑ l ∈ Finset.range (D+1),coef p (-(l:ℤ))*z^(-(l:ℤ)) := by
  rw [nonpos_projection_expand p D h,eval_sum]
  simp_rw [eval_mono]

/-- Exact finite Dirichlet reconstruction of the Riesz projection on
every point of the unit circle. -/
theorem projection_grid_identity (p:Laurent)(D N:ℕ)(h:Band D p)(hN:2*D<N)
    (z:ℂ)(hz:‖z‖=1):
    (N:ℂ)*evalL (project (fun j=>j≤0) p) z (norm_one_ne_zero hz)=
      ∑ j ∈ Finset.range N,evalL p (z*root N^j)
        (norm_one_ne_zero (rotated_sample_norm z hz N j))*dirKernel D (root N^j) := by
  rw [projection_eval_sum p D h z hz,Finset.mul_sum]
  symm
  calc
    _ = ∑ j ∈ Finset.range N,∑ l ∈ Finset.range (D+1),
        evalL p (z*root N^j) (norm_one_ne_zero (rotated_sample_norm z hz N j))*(root N^j)^l := by
      simp_rw [dirKernel,Finset.mul_sum]
    _ = ∑ l ∈ Finset.range (D+1),∑ j ∈ Finset.range N,
        evalL p (z*root N^j) (norm_one_ne_zero (rotated_sample_norm z hz N j))*(root N^j)^l := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro l hl
      have hl':l≤D:=by have :=Finset.mem_range.mp hl;omega
      have hsep:∀ i∈supp p,(i-(-(l:ℤ))).natAbs<N:=by
        intro i hi
        have H:=h i hi
        omega
      have he:=rotated_grid_extract p z hz N (by omega) (-(l:ℤ)) hsep
      simpa only [neg_neg,zpow_natCast] using he

theorem projection_circle_bound (p:Laurent)(D N:ℕ)(h:Band D p)(hN:2*D<N)(hN2:2≤N)
    (B:ℝ)(hB:CircleBound p B):
    CircleBound (project (fun j=>j≤0) p) (B*(1+harmonic (N-1))) := by
  intro z hz
  have hp:=projection_grid_identity p D N h hN z hz
  have hN0:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have hBN:0≤B:=circle_nonneg hB
  have hsum:(N:ℝ)*‖evalL (project (fun j=>j≤0) p) z (norm_one_ne_zero hz)‖≤
    (N:ℝ)*(B*(1+harmonic (N-1))) := calc
      _ = ‖(N:ℂ)*evalL (project (fun j=>j≤0) p) z (norm_one_ne_zero hz)‖:=by rw [norm_mul,Complex.norm_natCast]
      _ = _:=congrArg norm hp
      _ ≤ ∑ j ∈ Finset.range N,‖evalL p (z*root N^j)
          (norm_one_ne_zero (rotated_sample_norm z hz N j))*dirKernel D (root N^j)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range N,B*‖dirKernel D (root N^j)‖ := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hB _ (rotated_sample_norm z hz N j)) (norm_nonneg _)
      _ = B*(∑ j ∈ Finset.range N,‖dirKernel D (root N^j)‖):=by rw [Finset.mul_sum]
      _ ≤ B*((N:ℝ)*(1+harmonic (N-1))):=
        mul_le_mul_of_nonneg_left (kernel_total_bound D N hN2 (by omega)) hBN
      _ = _:=by ring
  exact le_of_mul_le_mul_left hsum hN0

lemma halfNeg_as_full (p:Laurent):
    halfNeg p=project (fun j=>j≤0) p-scalar (coef p 0/2) := by
  apply laurent_ext
  intro j
  rw [halfNeg_coef,coef_sub,coef_project]
  unfold scalar
  rw [coef_mono]
  rcases lt_trichotomy j 0 with hj|hj|hj
  · rw [ite_eq_left hj,ite_eq_left hj.le,ite_eq_right (by omega),sub_zero]
  · subst j
    simp
    ring
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),sub_zero]

/-- Coarse polynomial-grid form of the exact logarithmic Riesz bound.
For fixed E it is linear in the base n, not in the degree n^E. -/
theorem halfNeg_circle_bound (p:Laurent)(n E:ℕ)(hn:3≤n)(h:Band (n^E) p)(B:ℝ)(hB:CircleBound p B):
    CircleBound (halfNeg p) (((E:ℝ)+4)*(n:ℝ)*B) := by
  let D:=n^E
  let N:=n^(E+1)
  have hD:0<D:=by dsimp [D];positivity
  have hN:2*D<N := by
    dsimp [N]
    rw [pow_succ]
    change 2*D<D*n
    exact (Nat.mul_lt_mul_of_pos_right (show 2<n by omega) hD).trans_eq (Nat.mul_comm n D)
  have hN2:2≤N:=by omega
  have hH:harmonic (N-1)≤1+((E:ℝ)+1)*((n:ℝ)-1) := by
    refine (harmonic_mono (Nat.sub_le N 1)).trans ?_
    have ht:=harmonic_pow_le n (E+1) (by omega)
    simpa [N] using ht
  have hp:=projection_circle_bound p D N h hN hN2 B hB
  intro z hz
  rw [halfNeg_as_full,eval_sub,eval_scalar]
  have hcoef:‖coef p 0/2‖≤B/2 := by
    rw [norm_div,Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right (coef_le_circle p B hB 0) (by norm_num)
  have h0:0≤B:=circle_nonneg hB
  have h1:0≤(E:ℝ):=by positivity
  have h2:3≤(n:ℝ):=by exact_mod_cast hn
  calc
    _ ≤ ‖evalL (project (fun j=>j≤0) p) z (norm_one_ne_zero hz)‖+‖coef p 0/2‖:=norm_sub_le _ _
    _ ≤ B*(1+harmonic (N-1))+B/2:=add_le_add (hp z hz) hcoef
    _ ≤ B*(1+(1+((E:ℝ)+1)*((n:ℝ)-1)))+B/2:=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hH) h0) le_rfl
    _ ≤ _ := by
      have hA:1+(1+((E:ℝ)+1)*((n:ℝ)-1))+1/2≤((E:ℝ)+4)*(n:ℝ) := by nlinarith
      have h:=mul_le_mul_of_nonneg_left hA h0
      nlinarith

#print axioms rotated_grid_extract
#print axioms projection_grid_identity
#print axioms halfNeg_circle_bound
end BaxterNLFT
end
