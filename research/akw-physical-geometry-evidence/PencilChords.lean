import KernelFace
import SlotRigidity

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace AKW
noncomputable section
open scoped BigOperators Matrix
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I] {m k : ℕ}

def chg (x : I → ℝ) (i j : I) (p : I) : ℝ := x (Equiv.swap i j p)

omit [Fintype I] in
theorem chg_fixed {x : I → ℝ} {i j : I} (h : x i = x j) : chg x i j = x := by
  funext p
  by_cases hp : p=i
  · subst p; simpa [chg] using h.symm
  by_cases hq : p=j
  · subst p; simpa [chg] using h
  simp [chg, Equiv.swap_apply_of_ne_of_ne hp hq]

omit [Fintype I] in
theorem permAPPT_chg {x : I → ℝ} (hx : permAPPT (m:=m) (k:=k) x) (i j : I) :
    permAPPT (m:=m) (k:=k) (chg x i j) := by
  intro σ v; exact hx (σ.trans (Equiv.swap i j)) v

omit [Fintype I] [DecidableEq I] in
theorem pencil_chord (a b : ℝ) (x y : I → ℝ) (σ : Uslot m k ≃ I) :
    pencil (fun i => a*x i+b*y i) σ = a • pencil x σ + b • pencil y σ := by
  simp [pencil,Finset.smul_sum,← mul_smul,add_smul,Finset.sum_add_distrib]

omit [Fintype I] [DecidableEq I] in
theorem pencil_sub (x y : I → ℝ) (σ : Uslot m k ≃ I) :
    pencil (x-y) σ = pencil x σ - pencil y σ := by
  simp [pencil,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]

omit [Fintype I] in
theorem pencil_single (i : I) (c : ℝ) (σ : Uslot m k ≃ I) :
    pencil (Pi.single i c) σ = c • slotM (σ.symm i) := by
  classical
  unfold pencil
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp
  · intro j _ hj
    have : σ j ≠ i := fun he => hj (σ.injective (he.trans (σ.apply_symm_apply i).symm))
    simp [Pi.single_eq_of_ne this]
  · simp

omit [Fintype I] in
theorem sub_chg_single (x : I → ℝ) {i j : I} (hij : i ≠ j) :
    x-chg x i j = Pi.single i (x i-x j) - Pi.single j (x i-x j) := by
  ext p
  by_cases hp : p=i
  · subst p; simp [chg, Pi.single_apply, hij]
  by_cases hq : p=j
  · subst p; simp [chg, Pi.single_apply, Ne.symm hij]
  simp [chg, Equiv.swap_apply_of_ne_of_ne hp hq, Pi.single_apply,hp,hq]

omit [Fintype I] [DecidableEq I] in
theorem chord_kernel_left {x y z : I → ℝ} {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (hy : permAPPT (m:=m) (k:=k) y) (hz : permAPPT (m:=m) (k:=k) z)
    (h : ∀ i, a*y i+b*z i=x i) (σ : Uslot m k ≃ I) {v : Fin m → ℝ}
    (hv : pencil x σ *ᵥ v = 0) : pencil y σ *ᵥ v = 0 := by
  have hy' := (permAPPT_iff_psd y).mp hy σ
  have hz' := (permAPPT_iff_psd z).mp hz σ
  have hy0 : 0≤quad (pencil y σ) v := by simpa [quad,star_trivial] using hy'.dotProduct_mulVec_nonneg v
  have hz0 : 0≤quad (pencil z σ) v := by simpa [quad,star_trivial] using hz'.dotProduct_mulVec_nonneg v
  have hx0 : quad (pencil x σ) v = 0 := by simp [quad,hv]
  have HP : pencil x σ = a • pencil y σ + b • pencil z σ := by rw [← funext h, pencil_chord]
  have hzsum : a * quad (pencil y σ) v + b * quad (pencil z σ) v = 0 := by
    simpa only [HP,quad,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul] using hx0
  have hyz : quad (pencil y σ) v = 0 := by
    by_contra hn
    have := mul_pos ha (lt_of_le_of_ne hy0 (Ne.symm hn))
    linarith [mul_nonneg hb.le hz0]
  exact hy'.dotProduct_mulVec_zero_iff.mp (by simpa [quad,star_trivial] using hyz)

omit [Fintype I] in
theorem active_slots_of_chord_diff {x y z : I → ℝ} {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (hy : permAPPT (m:=m) (k:=k) y) (hz : permAPPT (m:=m) (k:=k) z)
    (h : ∀ i, a*y i+b*z i=x i) {i j : I} (hxij : x i = x j) (hyij : y i ≠ y j)
    (σ : Uslot m k ≃ I) {v : Fin m → ℝ} (hv : pencil x σ *ᵥ v = 0) :
    slotM (σ.symm i) *ᵥ v = slotM (σ.symm j) *ᵥ v := by
  have hij : i ≠ j := fun he => hyij (congrArg y he)
  have h₁ := chord_kernel_left ha hb hy hz h σ hv
  have h' (p : I) : a*chg y i j p + b*chg z i j p = x p :=
    (h (Equiv.swap i j p)).trans (congrFun (chg_fixed hxij) p)
  have h₂ := chord_kernel_left ha hb (permAPPT_chg hy i j) (permAPPT_chg hz i j) h' σ hv
  have hd : pencil (y-chg y i j) σ *ᵥ v = 0 := by
    rw [pencil_sub,sub_mulVec,h₁,h₂,sub_zero]
  rw [sub_chg_single y hij,pencil_sub,pencil_single,pencil_single,sub_mulVec,smul_mulVec,
    smul_mulVec,← smul_sub] at hd
  exact sub_eq_zero.mp ((smul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr hyij))

omit [Fintype I] in
theorem active_slots_of_chord_block {x y z : I → ℝ} {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (hy : permAPPT (m:=m) (k:=k) y) (hz : permAPPT (m:=m) (k:=k) z)
    (h : ∀ i, a*y i+b*z i=x i) {p q : I} (hx : x p=x q) (hyne : y p ≠ y q)
    {i j : I} (hi : x i=x p) (hj : x j=x p)
    (σ : Uslot m k ≃ I) {v : Fin m → ℝ} (hv : pencil x σ *ᵥ v = 0) :
    slotM (σ.symm i) *ᵥ v = slotM (σ.symm j) *ᵥ v := by
  by_cases hs : y i = y j
  · by_cases hip : y i = y p
    · have hiq : y i ≠ y q := hip ▸ hyne
      have hjq : y j ≠ y q := hs ▸ hiq
      exact (active_slots_of_chord_diff ha hb hy hz h (hi.trans hx) hiq σ hv).trans
        (active_slots_of_chord_diff ha hb hy hz h (hj.trans hx) hjq σ hv).symm
    · have hjp : y j ≠ y p := hs ▸ hip
      exact (active_slots_of_chord_diff ha hb hy hz h hi hip σ hv).trans
        (active_slots_of_chord_diff ha hb hy hz h hj hjp σ hv).symm
  · exact active_slots_of_chord_diff ha hb hy hz h (hi.trans hj.symm) hs σ hv

end
end AKW
