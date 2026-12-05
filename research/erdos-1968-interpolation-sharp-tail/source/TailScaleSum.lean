module
public import TailBase
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open Set Filter Finset
open scoped Classical BigOperators

private theorem scaleL_mono' {Δ:ℝ}(hΔ:0≤Δ) : Monotone (scaleL Δ) := by
  intro i j hij
  unfold scaleL
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hΔ

/-- The reciprocal factor costs only a fixed constant in the geometric
sum, including at a mesh point near the early unit-height cutoff. -/
private theorem exp_div_comparison {u L:ℝ}(hu:1≤u)(hUL:u≤L) :
    Real.exp u/u≤(2*Real.exp L/L)*Real.exp (-(L-u)/2) := by
  have hu0:0<u:=by linarith
  have hL0:0<L:=hu0.trans_le hUL
  have hX:0≤L-u:=sub_nonneg.mpr hUL
  have hstep : L≤u*(2*Real.exp ((L-u)/2)) := by
    have h₁ : L-u≤u*(L-u) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hu hX
    have h₂ : 1+(L-u)≤2*Real.exp ((L-u)/2) := by linarith [Real.add_one_le_exp ((L-u)/2)]
    have h₃:=mul_le_mul_of_nonneg_left h₂ hu0.le
    nlinarith only [h₁,h₃]
  have he : Real.exp u*Real.exp ((L-u)/2)=Real.exp L*Real.exp (-(L-u)/2) := by
    rw [←Real.exp_add,←Real.exp_add]
    congr 1; ring
  rw [show 2*Real.exp L/L*Real.exp (-(L-u)/2)=
      (2*Real.exp L*Real.exp (-(L-u)/2))/L by ring]
  apply (div_le_div_iff₀ hu0 hL0).2
  calc
    _ ≤ Real.exp u*(u*(2*Real.exp ((L-u)/2))) :=
      mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le
    _ = _ := by
      calc
        _ = 2*u*(Real.exp u*Real.exp ((L-u)/2)) := by ring
        _ = _ := by rw [he]; ring

private theorem geometric_mesh_mass {Δ:ℝ}(hΔ:0<Δ)(hΔ1:Δ≤1)(J:ℕ) :
    Δ*(∑ k∈Finset.range J,(Real.exp (-Δ/2))^k)≤3 := by
  let q:=Real.exp (-Δ/2)
  have hq0:0≤q:=(Real.exp_pos _).le
  have hq1:q≤1:=Real.exp_le_one_iff.mpr (by linarith)
  have hm:q*(1+Δ/2)≤1 := by
    calc
      _ ≤ q*Real.exp (Δ/2) := mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (Δ/2)]) hq0
      _ = 1 := by dsimp [q]; rw [←Real.exp_add,show -Δ/2+Δ/2=0 by ring,Real.exp_zero]
  have hΔq:=mul_le_mul_of_nonneg_right hΔ1 (sub_nonneg.mpr hq1)
  have hd:Δ≤3*(1-q):=by nlinarith only [hm,hΔq]
  have hsum:0≤∑ k∈Finset.range J,q^k :=
    Finset.sum_nonneg fun _ _=>pow_nonneg hq0 _
  change Δ*(∑ k∈Finset.range J,q^k)≤3
  calc
    _ ≤ 3*(1-q)*(∑ k∈Finset.range J,q^k) := mul_le_mul_of_nonneg_right hd hsum
    _ = 3*(1-q^J) := by rw [mul_assoc,mul_comm (1-q),geom_sum_mul_neg]
    _ ≤ 3 := by nlinarith only [pow_nonneg hq0 J]

private theorem mesh_exp_reflect {Δ:ℝ}{J k:ℕ}(hk:k<J) :
    Real.exp (-(scaleL Δ J-scaleL Δ (k+1))/2)=
      (Real.exp (-Δ/2))^(J-1-k) := by
  rw [←Real.exp_nat_mul]
  congr 1
  unfold scaleL
  rw [show J-1-k=J-(k+1) by omega,Nat.cast_sub (by omega : k+1≤J),Nat.cast_add,Nat.cast_one]
  ring

/-- Exact finite estimate Δ Σ exp(L_k)/L_k ≤ 6 exp(L_J)/L_J.
The constant is uniform for all meshes with 0<Δ≤1. -/
theorem scale_exp_sum_bound {Δ:ℝ}(hΔ:0<Δ)(hΔ1:Δ≤1){j J:ℕ}(hj:j≤J)
    (hjL:1≤scaleL Δ j) :
    Δ*(∑ k∈Finset.Ico j J,Real.exp (scaleL Δ (k+1))/scaleL Δ (k+1)) ≤
      6*Real.exp (scaleL Δ J)/scaleL Δ J := by
  let L:=scaleL Δ J
  let q:=Real.exp (-Δ/2)
  have hL:1≤L:=hjL.trans (scaleL_mono' hΔ.le hj)
  have hL0:0<L:=by linarith
  have hC:0≤2*Real.exp L/L:=by positivity
  have hterm : (∑ k∈Finset.Ico j J,Real.exp (scaleL Δ (k+1))/scaleL Δ (k+1)) ≤
      (2*Real.exp L/L)*∑ k∈Finset.Ico j J,q^(J-1-k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hku : 1≤scaleL Δ (k+1) := hjL.trans
      (scaleL_mono' hΔ.le (by have :=(Finset.mem_Ico.mp hk).1; omega))
    have huk : scaleL Δ (k+1)≤L := scaleL_mono' hΔ.le
      (by have :=(Finset.mem_Ico.mp hk).2; omega)
    have h:=exp_div_comparison hku huk
    change _≤(2*Real.exp L/L)*Real.exp (-(scaleL Δ J-scaleL Δ (k+1))/2) at h
    rw [mesh_exp_reflect (Finset.mem_Ico.mp hk).2] at h
    exact h
  have hgeo : Δ*(∑ k∈Finset.Ico j J,q^(J-1-k))≤3 := by
    calc
      _ ≤ Δ*∑ k∈Finset.range J,q^(J-1-k) := by
        apply mul_le_mul_of_nonneg_left _ hΔ.le
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk=>Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
          (fun _ _ _=>pow_nonneg (Real.exp_pos _).le _)
      _ = Δ*(∑ k∈Finset.range J,q^k) := by
        rw [Finset.sum_range_reflect (fun k=>q^k) J]
      _ ≤ 3 := geometric_mesh_mass hΔ hΔ1 J
  calc
    _ ≤ Δ*((2*Real.exp L/L)*∑ k∈Finset.Ico j J,q^(J-1-k)) :=
      mul_le_mul_of_nonneg_left hterm hΔ.le
    _ = (2*Real.exp L/L)*(Δ*∑ k∈Finset.Ico j J,q^(J-1-k)) := by ring
    _ ≤ (2*Real.exp L/L)*3 := mul_le_mul_of_nonneg_left hgeo hC
    _ = _ := by ring

/-- Only a crude error-factor bound is necessary, since the far-Poisson
error is chosen arbitrarily small before h and n. -/
theorem scale_recip_sum_bound {Δ:ℝ}(hΔ:0<Δ){j J:ℕ}(hj:j≤J)
    (hjL:1≤scaleL Δ j) :
    Δ*(∑ k∈Finset.Ico j J,1/scaleL Δ (k+1))≤scaleL Δ J := by
  have hsum:(∑ k∈Finset.Ico j J,1/scaleL Δ (k+1)) ≤ ((J-j:ℕ):ℝ) := by
    calc
      _ ≤ ∑ k∈Finset.Ico j J,(1:ℝ) := by
        apply Finset.sum_le_sum
        intro k hk
        have hL : 1≤scaleL Δ (k+1) := hjL.trans
          (scaleL_mono' hΔ.le (by have :=(Finset.mem_Ico.mp hk).1;omega))
        exact (div_le_iff₀ (by linarith : 0<scaleL Δ (k+1))).2 (by simpa using hL)
      _ = _ := by simp [Nat.card_Ico]
  calc
    _ ≤ Δ*((J-j:ℕ):ℝ) := mul_le_mul_of_nonneg_left hsum hΔ.le
    _ ≤ Δ*(J:ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le J j) hΔ.le
    _ = _ := by unfold scaleL; ring

/-- The split index has height in [1,2], and precedes every terminal mesh
whose height is ≥2. Thus its unweighted ramp bound has an absolute constant. -/
theorem scale_cut_index {Δ:ℝ}(hΔ:0<Δ)(hΔ1:Δ≤1){J:ℕ}(hJ:2≤scaleL Δ J) :
    ∃ j:ℕ,0<j ∧ j≤J ∧ 1≤scaleL Δ j ∧ scaleL Δ j≤2 := by
  let j:=Nat.ceil (1/Δ)
  have hq:0<1/Δ:=by positivity
  have hlo : 1/Δ ≤ (j:ℝ) := Nat.le_ceil _
  have hhi : (j:ℝ)<1/Δ+1 := Nat.ceil_lt_add_one hq.le
  have hj0:0<j := by
    by_contra! h
    have hz:j=0:=by omega
    rw [hz,Nat.cast_zero] at hlo
    linarith
  have hLlo:1≤scaleL Δ j := by
    unfold scaleL
    exact (div_le_iff₀ hΔ).mp hlo
  have hLhi:scaleL Δ j≤2 := by
    unfold scaleL
    have hm:=mul_lt_mul_of_pos_right hhi hΔ
    rw [add_mul,div_mul_cancel₀ _ hΔ.ne',one_mul] at hm
    linarith
  have hjJ : j≤J := by
    apply Nat.ceil_le.2
    apply (div_le_iff₀ hΔ).2
    unfold scaleL at hJ
    linarith
  exact ⟨j,hj0,hjJ,hLlo,hLhi⟩

end Erdos1968Tail
