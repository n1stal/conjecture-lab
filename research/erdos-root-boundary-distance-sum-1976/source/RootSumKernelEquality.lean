module
public import RootSumKernelDeficitScalar
public import Mathlib.Tactic.FunProp
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section
noncomputable section
namespace Erdos1976RootSum
open Finset Filter
open scoped BigOperators Classical Topology

/-- Continuous extension of the strict second-row determinant deficit.
Because dividedPower is polynomial, this also retains positive loss at
coincident nonzero coordinates. -/
theorem kernel_pair_deficit {m:ℕ}(z:Fin (m+2)→ℂ)
    (hz:∀i,‖z i‖<1) :
    diskCrossProduct z ≤
      (1-‖z 1‖^(2*(m+2))-pairDeficit (m+2) (z 0) (z 1))*
      (∏i∈Finset.univ.erase (1:Fin (m+2)), (1-‖z i‖^(2*(m+2)))) := by
  obtain ⟨s,hs,he⟩ := disk_injective_approx z hz
  let f : (Fin (m+2)→ℂ)→ℝ := fun w=>
    (1-‖w 1‖^(2*(m+2))-pairDeficit (m+2) (w 0) (w 1))*
    (∏i∈Finset.univ.erase (1:Fin (m+2)), (1-‖w i‖^(2*(m+2))))
  have hleft : Continuous (fun w:Fin (m+2)→ℂ=>diskCrossProduct w) := by
    unfold diskCrossProduct
    fun_prop
  have hright : Continuous f := by
    unfold f pairDeficit dividedPower
    fun_prop
  change diskCrossProduct z≤f z
  apply le_of_tendsto_of_tendsto ((hleft.tendsto z).comp hs) ((hright.tendsto z).comp hs)
  filter_upwards [he] with k hk
  exact kernel_pair_deficit_distinct (s k) hk.2 hk.1

private theorem pair_perm {m:ℕ}(i j:Fin (m+2))(hij:i≠j) :
    ∃σ:Equiv.Perm (Fin (m+2)),σ 0=i ∧ σ 1=j := by
  let e := Equiv.swap (0:Fin (m+2)) i
  have he0 : e 0=i := by simp [e]
  let k := e.symm j
  have hk : k≠0 := by
    intro h
    have hh := congrArg e h
    change e (e.symm j)=e 0 at hh
    rw [Equiv.apply_symm_apply,he0] at hh
    exact hij hh.symm
  let σ := (Equiv.swap (1:Fin (m+2)) k).trans e
  refine ⟨σ,?_,?_⟩
  · change e (Equiv.swap 1 k 0)=i
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.zero_ne_one : (0:Fin (m+2))≠1) hk.symm,he0]
  · change e (Equiv.swap 1 k 1)=j
    rw [Equiv.swap_apply_left]
    exact e.apply_symm_apply j

private theorem diskCrossProduct_perm {n:ℕ}(z:Fin n→ℂ)(σ:Equiv.Perm (Fin n)) :
    diskCrossProduct (z∘σ)=diskCrossProduct z := by
  unfold diskCrossProduct
  simp only [Function.comp_apply]
  calc
    _=∏i,∏j,‖1-z (σ i)*star (z j)‖ := by
      apply Finset.prod_congr rfl
      intro i _
      exact Equiv.prod_comp σ (fun j=>‖1-z (σ i)*star (z j)‖)
    _=_:=Equiv.prod_comp σ (fun i=>∏j,‖1-z i*star (z j)‖)

/-- Equality in the variable disk bound kills the actual divided power
for every pair of distinct labelled coordinates. -/
theorem kernel_eq_pair_zero {m:ℕ}(z:Fin (m+2)→ℂ)
    (hz:∀i,‖z i‖<1)
    (heq:diskCrossProduct z=∏ i, (1-‖z i‖^(2*(m+2))))
    (i j:Fin (m+2))(hij:i≠j) : dividedPower (m+2) (z i) (z j)=0 := by
  obtain ⟨σ,h0,h1⟩ := pair_perm i j hij
  let w := z∘σ
  have hw (i:Fin (m+2)) : ‖w i‖<1 := hz (σ i)
  let f : Fin (m+2)→ℝ := fun i=>1-‖w i‖^(2*(m+2))
  let B := ∏i∈univ.erase (1:Fin (m+2)),f i
  have hf (i:Fin (m+2)) : 0<f i := by
    unfold f
    apply sub_pos.mpr
    have h := pow_lt_pow_left₀ (hw i) (norm_nonneg _) (n:=2*(m+2)) (by omega)
    simpa using h
  have hB : 0<B := prod_pos fun i _=>hf i
  have hew : diskCrossProduct w=∏i,f i := by
    rw [diskCrossProduct_perm,heq]
    symm
    exact Equiv.prod_comp σ (fun k=>1-‖z k‖^(2*(m+2)))
  have hsplit : (∏i,f i)=f 1*B :=
    (Finset.mul_prod_erase univ f (mem_univ (1:Fin (m+2)))).symm
  have h := kernel_pair_deficit w hw
  change diskCrossProduct w≤(f 1-pairDeficit (m+2) (w 0) (w 1))*B at h
  rw [hew,hsplit] at h
  have hδle := le_of_mul_le_mul_right h hB
  have hδ0 := pairDeficit_nonneg (m+2) (hw 0) (hw 1)
  have hδ : pairDeficit (m+2) (w 0) (w 1)=0 := by linarith
  have ha : 0<1-‖w 0‖^2 := by
    nlinarith [mul_pos (sub_pos.mpr (hw 0)) (show 0<1+‖w 0‖ by positivity)]
  have hb : 0<1-‖w 1‖^2 := by
    nlinarith [mul_pos (sub_pos.mpr (hw 1)) (show 0<1+‖w 1‖ by positivity)]
  unfold pairDeficit at hδ
  have hsq : ‖dividedPower (m+2) (w 0) (w 1)‖^2=0 :=
    (mul_eq_zero.mp hδ).resolve_left (mul_pos ha hb).ne'
  have hnorm : ‖dividedPower (m+2) (w 0) (w 1)‖=0 := by
    by_contra hne
    exact pow_ne_zero 2 hne hsq
  have hzero := norm_eq_zero.mp hnorm
  simpa only [w,Function.comp_apply,h0,h1] using hzero

/-- At a positive common radius, equality in the true kernel product
forces a distinct equally powered tuple. In particular this excludes
repeated roots rather than assuming distinctness. -/
theorem variable_kernel_eq_forces_regular {n:ℕ}(hn:2≤n)(z:Fin n→ℂ)
    (hρ:∃ρ:ℝ,0<ρ ∧ ρ<1 ∧ ∀i,‖z i‖=ρ)
    (heq:(∏i,∏j,‖1-z i*star (z j)‖)=∏ i, (1-‖z i‖^(2*n))) :
    Function.Injective z ∧ ∀i j,(z i)^n=(z j)^n := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hn
  have hn' : n=m+2 := by omega
  clear hm
  subst n
  obtain ⟨ρ,hρ0,hρ1,hzρ⟩ := hρ
  have hz (i:Fin (m+2)) : ‖z i‖<1 := by rw [hzρ i]; exact hρ1
  have heq' : diskCrossProduct z=∏ i, (1-‖z i‖^(2*(m+2))) := heq
  have hdd (i j:Fin (m+2))(hij:i≠j) : dividedPower (m+2) (z i) (z j)=0 :=
    kernel_eq_pair_zero z hz heq' i j hij
  constructor
  · intro i j hij
    by_contra hne
    have h := hdd i j hne
    rw [hij,dividedPower_self] at h
    have hnj : z j≠0 := by
      intro hzero
      have hh := hzρ j
      rw [hzero,norm_zero] at hh
      linarith
    exact mul_ne_zero (by exact_mod_cast (show m+2≠0 by omega))
      (pow_ne_zero _ hnj) h
  · intro i j
    by_cases hij:i=j
    · simp [hij]
    · have h := dividedPower_mul_sub (m+2) (z i) (z j)
      rw [hdd i j hij,zero_mul] at h
      exact sub_eq_zero.mp h.symm

#print axioms variable_kernel_eq_forces_regular

end Erdos1976RootSum
