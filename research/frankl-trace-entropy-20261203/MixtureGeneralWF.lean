import MixtureReductionWF
open scoped BigOperators
noncomputable section
namespace FranklJoinImage
open FranklWeighted
variable {α V : Type} [Fintype α] [Fintype V] [DecidableEq V]

theorem top_in_upper (H : Finset (Finset V)) (hTop : Finset.univ∈H)
    (B : Finset V) (W : Finset (Finset V)) (hW : UpperIn (maskImage H B) W)
    (hne : W.Nonempty) : Finset.univ∈W := by
  obtain ⟨A,hA⟩ := hne
  have hTop' : Finset.univ ∈ maskImage H B := by
    exact mem_maskImage.mpr ⟨_,hTop,Finset.union_eq_left.mpr (Finset.subset_univ _)⟩
  exact hW.2 A hA _ hTop' (Finset.subset_univ _)

theorem rank_one_rate (W : Finset (Finset V)) (htop : Finset.univ∈W)
    (h : W.card=1) (x : V) : rate W x=1 := by
  obtain ⟨A,e⟩ := Finset.card_eq_one.mp h
  rw [e,Finset.mem_singleton] at htop
  rw [←htop] at e
  rw [e]
  simp [rate,Finset.filter_singleton]

/-- Arbitrary finite real mixtures of uniform nonempty upper ideals on join
images cannot violate an ordinary universal UC abundance threshold. -/
theorem general_mixture (noEmpty : Bool) (c : ℝ) (hc : 0<c) (hc1 : c≤1)
    (hub : UniformBound noEmpty c)
    (H : Finset (Finset V)) (hH : UnionClosed H) (hTop : Finset.univ∈H)
    (hV : Nonempty V) (B : α→Finset V) (W : α→Finset (Finset V))
    (hne : ∀ a,(W a).Nonempty)
    (hup : ∀ a,UpperIn (maskImage H (B a)) (W a))
    (w : α→ℝ) (hw : ∀ a,0≤w a) (hn : ∑ a,w a=1) :
    ∃ x:V, c≤∑ a,w a*rate (W a) x := by
  classical
  let A := {a : α // 1<(W a).card}
  let s : ℝ := ∑ a:A,w a.val
  let t : ℝ := ∑ a ∈ Finset.univ.filter (fun a:α=>¬1<(W a).card), w a
  have hsum (f : α→ℝ) : (∑ a:A,f a.val) + ∑ a ∈ Finset.univ.filter (fun a:α=>¬1<(W a).card),f a = ∑ a,f a := by
    rw [←Finset.sum_subtype (Finset.univ.filter (fun a:α=>1<(W a).card)) (fun a => by simp) f]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  have hst : s+t=1 := by dsimp [s,t]; rw [hsum,hn]
  have hs0 : 0≤s := Finset.sum_nonneg (fun a _=>hw a.val)
  have ht0 : 0≤t := Finset.sum_nonneg (fun a _=>hw a)
  have hr (a : α) (ha : ¬1<(W a).card) (x : V) : rate (W a) x=1 := by
    have h1 : (W a).card=1 := by have := Finset.card_pos.mpr (hne a); omega
    exact rank_one_rate _ (top_in_upper H hTop _ _ (hup a) (hne a)) h1 x
  have hsplit (x : V) : (∑ a:A,w a.val*rate (W a.val) x)+t=∑ a,w a*rate (W a) x := by
    have hh := hsum (fun a=>w a*rate (W a) x)
    rw [show ∑ a ∈ Finset.univ.filter (fun a:α=>¬1<(W a).card), w a*rate (W a) x = t by
      unfold t
      apply Finset.sum_congr rfl; intro a ha; rw [hr a (Finset.mem_filter.mp ha).2 x,mul_one]] at hh
    exact hh
  by_cases hs : s=0
  · obtain ⟨x⟩ := hV
    refine ⟨x,?_⟩
    have hpos : 0≤∑ a:A,w a.val*rate (W a.val) x := Finset.sum_nonneg
      (fun a _=>mul_nonneg (hw a.val) (rate_bounds _ (hne a.val) x).1)
    linarith [hsplit x]
  · have hsp : 0<s := lt_of_le_of_ne hs0 (Ne.symm hs)
    let w' (a : A) := w a.val/s
    have hn' : ∑ a:A,w' a=1 := by
      simp only [w',div_eq_mul_inv,←Finset.sum_mul]
      change s*s⁻¹=1
      exact mul_inv_cancel₀ hs
    obtain ⟨x,hx⟩ := nondegenerate_reduce noEmpty c hc hub H hH hTop hV
      (fun a:A=>B a.val) (fun a:A=>W a.val) (fun a=>hup a.val) (fun a=>a.prop)
      w' (fun a=>div_nonneg (hw a.val) hs0) hn'
    have hbound : c*s≤∑ a:A,w a.val*rate (W a.val) x := by
      have h := mul_le_mul_of_nonneg_right hx hs0
      rw [Finset.sum_mul] at h
      refine h.trans_eq ?_
      apply Finset.sum_congr rfl
      intro a _
      dsimp [w']
      field_simp
    refine ⟨x,?_⟩
    rw [←hsplit x]
    nlinarith [mul_le_mul_of_nonneg_right hc1 ht0, show c*(s+t)=c by rw [hst,mul_one]]

#print axioms general_mixture
end FranklJoinImage
