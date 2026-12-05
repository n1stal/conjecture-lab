module
public import RootSumKernelCauchy
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section
noncomputable section
namespace Erdos1976RootSum
open Matrix Finset Complex Filter
open scoped BigOperators Classical ComplexOrder Topology
set_option maxHeartbeats 500000

lemma variable_kernel_distinct {n:ℕ}(z:Fin n→ℂ)
    (hz:∀i,‖z i‖<1) (hinj:Function.Injective z):
    diskCrossProduct z≤((Finset.univ : Finset (Fin n)).prod (fun i : Fin n => (1:ℝ) - ‖z i‖^(2*n))):=by
  let K:=diskKernel z
  let V:=Matrix.vandermonde z
  let A:=V*Vᴴ
  let d:Fin n→ℂ:=fun i=>z i^n
  have hA:A.PosDef:=disk_gram_posDef z hinj
  have hK:K.PosDef:=disk_kernel_posDef z hz hinj
  have hd:∀i,‖d i‖≤1:=by
    intro i
    dsimp [d]
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hz i).le
  have hrel:A=K-Matrix.diagonal d*K*(Matrix.diagonal d)ᴴ:=by
    have h:=disk_kernel_trunc (m:=n) z hz
    rw [disk_truncated_vandermonde] at h
    exact h
  have hcon:=disk_det_contraction K A d hK hA hd hrel
  have hdetA:‖A.det‖=‖V.det‖^2:=by
    unfold A
    rw [Matrix.det_mul,Matrix.det_conjTranspose,norm_mul,norm_star]
    ring
  have hC:=disk_cauchy_vandermonde z hz
  change ‖K.det‖*diskCrossProduct z=‖V.det‖^2 at hC
  rw [hdetA,←hC] at hcon
  have hk:0<‖K.det‖:=norm_pos_iff.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mp hK.isUnit).ne_zero
  apply le_of_mul_le_mul_left _ hk
  calc
    _≤‖K.det‖*((Finset.univ : Finset (Fin n)).prod (fun i : Fin n => (1:ℝ) - ‖d i‖^2)):=hcon
    _=_:=by
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      dsimp [d]
      rw [norm_pow,←pow_mul,mul_comm n 2]

/-- Approximate a finite tuple in the open disk by injective tuples
inside that same disk. No nonvanishing determinant is assumed at repeated
points. -/
lemma disk_injective_approx {n:ℕ}(z:Fin n→ℂ) (hz:∀i,‖z i‖<1):
    ∃s:ℕ→Fin n→ℂ,Tendsto s atTop (𝓝 z) ∧
      ∀ᶠ m in atTop,Function.Injective (s m) ∧ ∀ i,‖s m i‖<1:=by
  let ε:ℕ→ℝ:=fun m=>((m:ℝ)+1)⁻¹
  let s:ℕ→Fin n→ℂ:=fun m i=>z i+(ε m:ℂ)*(i.val:ℂ)
  have hε:Tendsto ε atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hεC:Tendsto (fun m=>(ε m:ℂ)) atTop (𝓝 (0:ℂ)):=by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hε
  have hs (i:Fin n):Tendsto (fun m=>s m i) atTop (𝓝 (z i)):=by
    have hc : Tendsto (fun _ : ℕ => z i) atTop (𝓝 (z i)) := tendsto_const_nhds
    have h:=hc.add (hεC.mul_const (i.val:ℂ))
    simpa [s] using h
  have hnorm:∀ᶠ m in atTop,∀i:Fin n,‖s m i‖<1:=by
    apply Filter.eventually_all.mpr
    intro i
    exact (hs i).norm.eventually (Iio_mem_nhds (hz i))
  have hpair (i j:Fin n):∀ᶠ m in atTop,i≠j→s m i≠s m j:=by
    by_cases hij:z i=z j
    · apply Eventually.of_forall
      intro m hne he
      have hn:ε m≠0:=by dsimp [ε];positivity
      have hnC:(ε m:ℂ)≠0:=by exact_mod_cast hn
      have heq:(ε m:ℂ)*(i.val:ℂ)=(ε m:ℂ)*(j.val:ℂ):=by
        dsimp [s] at he
        rw [hij] at he
        exact add_left_cancel he
      have hv:(i.val:ℂ)=(j.val:ℂ):=mul_left_cancel₀ hnC heq
      exact hne (Fin.ext (by exact_mod_cast hv))
    · have hD:(z i-z j)∈({0}ᶜ:Set ℂ):=by simp [sub_ne_zero.mpr hij]
      have hh:∀ᶠ m in atTop,s m i-s m j∈({0}ᶜ:Set ℂ):=
        ((hs i).sub (hs j)).eventually (isOpen_compl_singleton.mem_nhds hD)
      filter_upwards [hh] with m hm _
      exact sub_ne_zero.mp (by simpa only [Set.mem_compl_iff,Set.mem_singleton_iff] using hm)
  have hinj:∀ᶠ m in atTop,Function.Injective (s m):=by
    have h:∀ᶠ m in atTop,∀i j:Fin n,i≠j→s m i≠s m j:=
      Filter.eventually_all.mpr (fun i=>Filter.eventually_all.mpr (fun j=>hpair i j))
    filter_upwards [h] with m hm
    intro i j he
    by_contra hne
    exact hm i j hne he
  exact ⟨s,tendsto_pi_nhds.mpr hs,hinj.and hnorm⟩

/-- Actual variable-radius disk-kernel inequality, including repeated
points by an explicit finite-tuple approximation. -/
theorem variable_kernel {n:ℕ}(z:Fin n→ℂ) (hz:∀i,‖z i‖<1):
    (∏ i : Fin n, ∏ j : Fin n, ‖1-z i*star (z j)‖)≤((Finset.univ : Finset (Fin n)).prod (fun i : Fin n => (1:ℝ) - ‖z i‖^(2*n))):=by
  obtain ⟨s,hs,he⟩:=disk_injective_approx z hz
  have hleft:Continuous (fun w:Fin n→ℂ=>diskCrossProduct w):=by
    unfold diskCrossProduct
    fun_prop
  have hright:Continuous (fun w:Fin n→ℂ=>((Finset.univ : Finset (Fin n)).prod (fun i : Fin n => (1:ℝ) - ‖w i‖^(2*n)))):=by fun_prop
  have hl: Tendsto (fun m=>diskCrossProduct (s m)) atTop (𝓝 (diskCrossProduct z)):=
    (hleft.tendsto z).comp hs
  have hr:Tendsto (fun m=>((Finset.univ : Finset (Fin n)).prod (fun i : Fin n => (1:ℝ) - ‖s m i‖^(2*n)))) atTop (𝓝 (((Finset.univ : Finset (Fin n)).prod (fun i : Fin n => (1:ℝ) - ‖z i‖^(2*n))))):=
    (hright.tendsto z).comp hs
  change diskCrossProduct z≤_
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [he] with m hm
  exact variable_kernel_distinct (s m) hm.2 hm.1

#print axioms variable_kernel
end Erdos1976RootSum
