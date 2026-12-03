import FeasibleSlopes

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace AKW
noncomputable section
open scoped BigOperators Matrix
open Matrix

def Nonconstant {I : Type*} (x : I → ℝ) : Prop := ∃ i j, x i ≠ x j

theorem nonconstant_outside {I : Type*} {x : I → ℝ} (hn : Nonconstant x) (p : I) :
    ∃ j, x j ≠ x p := by
  rcases hn with ⟨i,j,h⟩
  by_cases hi : x i=x p
  · exact ⟨j,fun hj => h (hi.trans hj.symm)⟩
  · exact ⟨i,hi⟩

theorem fullrank_sorting {I : Type*} [Fintype I] [LinearOrder I] {m k : ℕ} {x : I → ℝ}
    (hx : x ∈ (sortedFullPencilSet m k I).extremePoints ℝ)
    (hpos : ∀ i, 0<x i) (hnon : Nonconstant x) :
    x ∈ (unorderedPencilSet (m:=m) (k:=k) I).extremePoints ℝ := by
  classical
  have hxS := hx.1
  have hxA := hxS.1
  refine ⟨hxA,?_⟩
  intro y hy z hz hs
  rcases hs with ⟨a,b,ha,hb,_,hh⟩
  have h (i) : a*y i+b*z i=x i := congrFun hh i
  by_contra hne
  by_cases hsame : ∀ i j, x i=x j → y i=y j
  · let d := bump y x (-1)
    have dm : mass d=0 := by rw [mass_bump, hy.2.1, hxA.2.1]; ring
    have ds (i j) (he : x i=x j) : d i=d j := by simp [d,bump,he,hsame i j he]
    have dnon : ∃ i, d i ≠ 0 := by
      by_contra! hz'
      apply hne; funext i; have := hz' i; dsimp [d,bump] at this; linarith
    have dk (σ : Uslot m k ≃ I) (v : Fin m → ℝ) (hv : pencil x σ *ᵥ v=0) :
        pencil d σ *ᵥ v=0 := by
      rw [pencil_bump, add_mulVec, smul_mulVec, chord_kernel_left ha hb hy.2.2 hz.2.2 h σ hv, hv]
      simp
    exact no_sorted_extreme_of_active_slope hxS hpos dm ds dnon dk hx
  · push Not at hsame
    obtain ⟨p,q,hxq,hyq⟩ := hsame
    let f := blockIndicator x p
    let d := bump f x (-mass f)
    have fm : 0<mass f := by
      refine Finset.sum_pos' (fun j _ => ?_) ⟨p,Finset.mem_univ _,?_⟩
      · simp [f,blockIndicator]; split <;> norm_num
      · simp [f,blockIndicator]
    have dm : mass d=0 := by rw [mass_bump,hxA.2.1]; ring
    have ds (i j) (he : x i=x j) : d i=d j := by simp [d,bump,f,blockIndicator,he]
    have dnon : ∃ i, d i≠0 := by
      obtain ⟨i,hi⟩ := nonconstant_outside hnon p
      refine ⟨i,?_⟩
      have fz : f i=0 := by simp [f,blockIndicator,hi]
      change f i + (-mass f)*x i ≠ 0
      rw [fz,zero_add]; exact mul_ne_zero (neg_ne_zero.mpr fm.ne') (hpos i).ne'
    have dk (σ : Uslot m k ≃ I) (v : Fin m → ℝ) (hv : pencil x σ *ᵥ v=0) :
        pencil d σ *ᵥ v=0 := by
      have hf : pencil f σ *ᵥ v = 0 := active_block_indicator ha hb hxA.2.2 hy.2.2 hz.2.2 h hxq hyq σ hv
      rw [pencil_bump,add_mulVec,smul_mulVec,hf,hv]; simp
    exact no_sorted_extreme_of_active_slope hxS hpos dm ds dnon dk hx

#print axioms fullrank_sorting
end
end AKW
