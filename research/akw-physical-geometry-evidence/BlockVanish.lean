import PencilChords

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace AKW
noncomputable section
open scoped BigOperators Matrix
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I] {m k : ℕ}

omit [Fintype I] [DecidableEq I] in
theorem swap_equal_quad_values {x : I → ℝ} {s t : Uslot m k} {v : Fin m → ℝ}
    (σ : Uslot m k ≃ I) (h : qslot v s = qslot v t) :
    quad (pencil x ((Equiv.swap s t).trans σ)) v = quad (pencil x σ) v := by
  let e := Equiv.swap s t
  have hc (j : Uslot m k) : qslot v (e j) = qslot v j := congrFun (chg_fixed h) j
  simp only [quad, pencil_eval]
  calc
    (∑ j, x (σ (e j)) * qslot v j) = ∑ j, x (σ (e j)) * qslot v (e j) :=
      Finset.sum_congr rfl fun j _ => by rw [hc]
    _ = _ := Equiv.sum_comp e (fun j => x (σ j) * qslot v j)

omit [Fintype I] in
theorem active_block_vanish {x y z : I → ℝ} {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (hxA : permAPPT (m:=m) (k:=k) x) (hy : permAPPT (m:=m) (k:=k) y)
    (hz : permAPPT (m:=m) (k:=k) z)
    (h : ∀ i, a*y i + b*z i=x i) {p q : I} (hx : x p=x q) (hyne : y p ≠ y q)
    {i : I} (hi : x i=x p) (σ : Uslot m k ≃ I) {v : Fin m → ℝ}
    (hv : pencil x σ *ᵥ v = 0) : slotM (σ.symm i) *ᵥ v = 0 := by
  classical
  have han := active_slots_of_chord_block ha hb hy hz h hx hyne hi rfl σ hv
  rw [han]
  let u := σ.symm p
  let f := σ.symm q
  have ne : u ≠ f := fun he => hyne (congrArg y (σ.symm.injective he))
  have huf : slotM u *ᵥ v = slotM f *ᵥ v :=
    active_slots_of_chord_diff ha hb hy hz h hx hyne σ hv
  by_contra hn
  have hu : qslot v u = 0 := by
    by_contra hne; exact ne (nonzero_action_injective huf hne)
  have hf : qslot v f = 0 := by rw [← qslot_eq, ← huf, qslot_eq, hu]
  obtain ⟨t,htu,hzt,htneg⟩ := zero_slot_partner hu hn
  let π := (Equiv.swap f t).trans σ
  have hπ : pencil x π *ᵥ v = 0 := by
    apply ((permAPPT_iff_psd x).mp hxA π).dotProduct_mulVec_zero_iff.mp
    simp only [star_trivial]
    change quad (pencil x π) v = 0
    rw [swap_equal_quad_values σ (hf.trans hzt.symm)]
    simp [quad,hv]
  have hπp : π.symm p = u := by
    change Equiv.swap f t u = u
    exact Equiv.swap_apply_of_ne_of_ne ne (Ne.symm htu)
  have hπq : π.symm q = t := by
    change Equiv.swap f t f = t; simp
  have hpt := active_slots_of_chord_diff ha hb hy hz h hx hyne π hπ
  rw [hπp,hπq,htneg] at hpt
  apply hn; funext j
  have hpj := congrFun hpt j
  change ((slotM u) *ᵥ v) j = -(((slotM u) *ᵥ v) j) at hpj
  change ((slotM u) *ᵥ v) j = 0; linarith

def blockIndicator (x : I → ℝ) (p : I) : I → ℝ := fun i => if x i=x p then 1 else 0

omit [Fintype I] in
theorem active_block_indicator {x y z : I → ℝ} {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (hxA : permAPPT (m:=m) (k:=k) x) (hy : permAPPT (m:=m) (k:=k) y)
    (hz : permAPPT (m:=m) (k:=k) z)
    (h : ∀ i, a*y i + b*z i=x i) {p q : I} (hx : x p=x q) (hyne : y p ≠ y q)
    (σ : Uslot m k ≃ I) {v : Fin m → ℝ} (hv : pencil x σ *ᵥ v = 0) :
    pencil (blockIndicator x p) σ *ᵥ v = 0 := by
  classical
  rw [pencil,sum_mulVec]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : x (σ j) = x p
  · have := active_block_vanish ha hb hxA hy hz h hx hyne hj σ hv
    simpa [blockIndicator,hj] using this
  · simp [blockIndicator,hj]

#print axioms active_block_indicator
end
end AKW
