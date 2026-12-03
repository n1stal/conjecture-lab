import FullRankSorting

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace AKW
noncomputable section
open scoped BigOperators Matrix
open Matrix

/-- Reassign one labelled slot, disturbing only the previous and desired labels. -/
def force {A I : Type*} [DecidableEq I] (e : A ≃ I) (s : A) (i : I) : A ≃ I :=
  e.trans (Equiv.swap (e s) i)

theorem force_same {A I : Type*} [DecidableEq I] (e : A ≃ I) (s : A) (i : I) :
    force e s i s = i := by simp [force]

theorem force_other {A I : Type*} [DecidableEq I] (e : A ≃ I) {r s : A} {i : I}
    (hrs : r ≠ s) (hri : e r ≠ i) : force e s i r = e r :=
  Equiv.swap_apply_of_ne_of_ne (fun he => hrs (e.injective he)) hri

theorem align_three {A I : Type*} [DecidableEq I] (e : A ≃ I) {p q r : A} {i j ℓ : I}
    (hpq : p≠q) (hpr : p≠r) (hqr : q≠r) (hij : i≠j) (hiℓ : i≠ℓ) (hjℓ : j≠ℓ) :
    ∃ σ : A ≃ I, σ p=i ∧ σ q=j ∧ σ r=ℓ := by
  let f := force e p i
  have fp : f p=i := force_same _ _ _
  let g := force f q j
  have gp : g p=i := (force_other f hpq (fp ▸ hij)).trans fp
  have gq : g q=j := force_same _ _ _
  let σ := force g r ℓ
  exact ⟨σ,(force_other g hpr (gp ▸ hiℓ)).trans gp,
    (force_other g hqr (gq ▸ hjℓ)).trans gq,force_same _ _ _⟩

theorem qslot_coordinate {m k : ℕ} (i : Fin m) (s : Uslot m k) :
    qslot (Pi.single i (1 : ℝ)) s = if s=Sum.inl (Sum.inl i) then 1 else 0 := by
  rcases s with (j|e)|(e|z)
  · by_cases h : j=i <;> simp [qslot, qpos, Pi.single_apply,h]
  · by_cases h : e.1.1=i
    · have hb : e.1.2 ≠ i := fun hb => e.2.ne (h.trans hb.symm)
      simp [qslot,qpos,Pi.single_apply,h,hb]
    · simp [qslot,qpos,Pi.single_apply,h]
  · by_cases h : e.1.1=i
    · have hb : e.1.2 ≠ i := fun hb => e.2.ne (h.trans hb.symm)
      simp [qslot,qpos,Pi.single_apply,h,hb]
    · simp [qslot,qpos,Pi.single_apply,h]
  · simp [qslot]

theorem coordinate_kernel {m k : ℕ} {I : Type*} {x : I → ℝ} (hx : permAPPT (m:=m) (k:=k) x)
    (σ : Uslot m k ≃ I) (i : Fin m) (hz : x (σ (.inl (.inl i)))=0) :
    pencil x σ *ᵥ Pi.single i 1 = 0 := by
  apply ((permAPPT_iff_psd x).mp hx σ).dotProduct_mulVec_zero_iff.mp
  simp only [star_trivial,pencil_eval]
  simp [qslot_coordinate,mul_ite,hz]

theorem rank_deficient_flat {m k : ℕ} (hm : 2≤m) {I : Type*} [DecidableEq I]
    (base : Uslot m k ≃ I) {x : I → ℝ} (hx : permAPPT (m:=m) (k:=k) x)
    {o i j : I} (ho : x o=0) (hio : i≠o) (hjo : j≠o) : x i=x j := by
  classical
  by_contra hne
  have hij : i≠j := fun h => hne (congrArg x h)
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  have hab : a≠b := by intro he; have := congrArg Fin.val he; dsimp [a,b] at this; omega
  let e : Pair m := ⟨(a,b),by change (0:ℕ)<1;decide⟩
  let D : Uslot m k := .inl (.inl a)
  let P : Uslot m k := .inl (.inr e)
  let N : Uslot m k := .inr (.inl e)
  obtain ⟨σ,hD,hP,hN⟩ := align_three base (p:=D) (q:=P) (r:=N)
    (by simp [D,P]) (by simp [D,N]) (by simp [P,N]) (Ne.symm hio) (Ne.symm hjo) hij
  let v : Fin m → ℝ := Pi.single a (1:ℝ)
  have hv : pencil x σ *ᵥ v=0 := coordinate_kernel hx σ a (hD ▸ ho)
  have hvo : pencil (chg x i j) σ *ᵥ v=0 := by
    apply coordinate_kernel (permAPPT_chg hx i j)
    change chg x i j (σ D)=0
    rw [hD]; simpa [chg,Equiv.swap_apply_of_ne_of_ne (Ne.symm hio) (Ne.symm hjo)] using ho
  have hd : pencil (x-chg x i j) σ *ᵥ v = 0 := by rw [pencil_sub,sub_mulVec,hv,hvo,sub_zero]
  rw [sub_chg_single x hij,pencil_sub,pencil_single,pencil_single,sub_mulVec,smul_mulVec,
    smul_mulVec,← smul_sub] at hd
  have heq := sub_eq_zero.mp ((smul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr hne))
  have hsp : σ.symm i=P := σ.symm_apply_eq.mpr hP.symm
  have hsn : σ.symm j=N := σ.symm_apply_eq.mpr hN.symm
  rw [hsp,hsn] at heq
  have hbad := congrFun heq b
  simp [P,N,slotM,edgeM,e,v,neg_mulVec,add_mulVec,single_mulVec,Function.update_apply,
    Pi.single_apply,hab,Ne.symm hab] at hbad
  norm_num at hbad

theorem rank_deficient_extreme {m k : ℕ} (hm : 2≤m) {I : Type*}
    [Fintype I] [DecidableEq I] [Nontrivial I] (base : Uslot m k ≃ I) {x : I → ℝ}
    (hx : x ∈ unorderedPencilSet (m:=m) (k:=k) I) {o : I} (ho : x o=0) :
    x ∈ (unorderedPencilSet (m:=m) (k:=k) I).extremePoints ℝ := by
  refine ⟨hx,?_⟩
  intro y hy z hz hs; rcases hs with ⟨a,b,ha,hb,_,h⟩
  have h₀ := congrFun h o
  change a*y o+b*z o=x o at h₀
  rw [ho] at h₀
  have hyo : y o=0 := by
    apply le_antisymm _ (hy.1 _)
    by_contra! hp
    linarith [mul_pos ha hp,mul_nonneg hb.le (hz.1 o)]
  obtain ⟨u,hu⟩ := exists_ne o
  have hxu : x u ≠ 0 := by
    intro he
    have hzero : ∀ i, x i = 0 := by
      intro i; by_cases hie : i=o
      · simpa [hie] using ho
      · exact (rank_deficient_flat hm base hx.2.2 ho hie hu).trans he
    have hmass := hx.2.1; simp [mass,hzero] at hmass
  apply eq_of_const_ratio hy.2.1 hx.2.1 (t:=y u / x u)
  intro i; by_cases hie : i=o
  · simp [hie,ho,hyo]
  · rw [rank_deficient_flat hm base hx.2.2 ho hie hu, rank_deficient_flat hm base hy.2.2 hyo hie hu]
    field_simp

#print axioms rank_deficient_extreme
end
end AKW
