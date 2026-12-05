/-
Copyright 2026 Jaime Nistal. AI-assisted proof by Codex.
SPDX-License-Identifier: Apache-2.0
Literal prime valuations and arithmetic cofactors. The classical factorization
bridge is also used in Kenta Kitamura's prior Apache-2.0 #539 proof
(commit 78e0a02a462321e110c182b58e48dbbb8280ad4b); credited, no PFR dependency.
-/
module
public import SharpReduction
public import SharpFinite
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
set_option linter.unusedVariables false
namespace Erdos539Sharp
noncomputable section
open scoped Classical BigOperators Pointwise
local instance (priority := 10000) numberZDecEq (I:Type) : DecidableEq (I→ℤ) := Classical.decEq _
local instance (priority := 10000) numberRDecEq (I:Type) : DecidableEq (I→ℝ) := Classical.decEq _

variable {ι:Type}

def cofactors (A:Finset ℕ) : Finset ℕ :=
  (A×ˢA).image fun p↦p.1/p.1.gcd p.2

def primeCoords (A:Finset ℕ) : Finset ℕ :=
  A.biUnion fun a↦a.factorization.support

def valuation (A:Finset ℕ) (a:ℕ) : ZVec (primeCoords A) :=
  fun p↦(a.factorization p.val:ℤ)

def expSet (A:Finset ℕ) : Finset (ZVec (primeCoords A)) :=
  A.image (valuation A)

lemma valuation_injOn (A:Finset ℕ) (hA:∀a∈A,0<a) :
    Set.InjOn (valuation A) A := by
  intro a ha b hb he
  apply Nat.factorization_inj (hA a ha).ne' (hA b hb).ne'
  ext p
  by_cases hp:p∈primeCoords A
  · have h := congrFun he ⟨p,hp⟩
    change (a.factorization p:ℤ)=(b.factorization p:ℤ) at h
    exact_mod_cast h
  · have h₁ : a.factorization p=0 := Finsupp.notMem_support_iff.mp (by
      intro h
      exact hp (Finset.mem_biUnion.mpr ⟨a,ha,h⟩))
    have h₂ : b.factorization p=0 := Finsupp.notMem_support_iff.mp (by
      intro h
      exact hp (Finset.mem_biUnion.mpr ⟨b,hb,h⟩))
    rw [h₁,h₂]

lemma expSet_card (A:Finset ℕ) (hA:∀a∈A,0<a) :
    (expSet A).card=A.card :=
  Finset.card_image_of_injOn (valuation_injOn A hA)

def zpd (x y:ZVec ι) : ZVec ι := fun i↦max (x i-y i) 0

def intPosDiff (F:Finset (ZVec ι)) : Finset (ZVec ι) :=
  (F×ˢF).image fun p↦zpd p.1 p.2

lemma zpd_sub_swap (x y:ZVec ι) :
    zpd x y-zpd y x=x-y := by
  funext i
  change max (x i-y i) 0-max (y i-x i) 0=x i-y i
  omega

lemma intDiff_card_lower (F:Finset (ZVec ι)) (hF:F.Nonempty) :
    F.card≤(intDiff F).card := by
  obtain ⟨a,ha⟩ := hF
  apply Finset.card_le_card_of_injOn (fun x:ZVec ι↦x-a)
  · intro x hx
    exact Finset.mem_image.mpr ⟨(x,a),Finset.mem_product.mpr ⟨hx,ha⟩,rfl⟩
  · intro x hx y hy h
    exact sub_left_inj.mp h

lemma intDiff_card_upper (F:Finset (ZVec ι)) :
    (intDiff F).card≤(intPosDiff F).card^2 := by
  let f : ZVec ι→ZVec ι×ZVec ι :=
    fun z↦(fun i↦max (z i) 0,fun i↦max (-z i) 0)
  have hf : Function.Injective f := by
    intro z w h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    funext i
    have h₁' := congrFun h₁ i
    have h₂' := congrFun h₂ i
    change max (z i) 0=max (w i) 0 at h₁'
    change max (-z i) 0=max (-w i) 0 at h₂'
    omega
  have hmap : ∀z∈intDiff F,f z∈intPosDiff F×ˢintPosDiff F := by
    intro z hz
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    apply Finset.mem_product.mpr
    constructor
    · exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩
    · refine Finset.mem_image.mpr ⟨(y,x),Finset.mem_product.mpr ⟨hy,hx⟩,?_⟩
      funext i
      change max (y i-x i) 0=max (-(x i-y i)) 0
      congr 1
      omega
  simpa [pow_two] using Finset.card_le_card_of_injOn f hmap hf.injOn

lemma gcd_valuation (A:Finset ℕ) {a b:ℕ} (ha:0<a) (hb:0<b) :
    valuation A (a/a.gcd b)=zpd (valuation A a) (valuation A b) := by
  have he : (a/a.gcd b).factorization = a.factorization-b.factorization := by
    rw [Nat.factorization_div (Nat.gcd_dvd_left a b),Nat.factorization_gcd ha.ne' hb.ne']
    ext p
    simp only [Finsupp.tsub_apply,Finsupp.inf_apply]
    omega
  funext p
  unfold valuation zpd
  rw [he,Finsupp.tsub_apply]
  by_cases h:b.factorization p.val ≤ a.factorization p.val
  · rw [Nat.cast_sub h,max_eq_left]
    apply sub_nonneg.mpr
    change (b.factorization p.val:ℤ)≤(a.factorization p.val:ℤ)
    exact_mod_cast h
  · have hh : a.factorization p.val ≤ b.factorization p.val := le_of_not_ge h
    rw [Nat.sub_eq_zero_of_le hh,Nat.cast_zero,max_eq_right]
    apply sub_nonpos.mpr
    change (a.factorization p.val:ℤ)≤(b.factorization p.val:ℤ)
    exact_mod_cast hh

lemma exp_posdiff_card_le (A:Finset ℕ) (hA:∀a∈A,0<a) :
    (intPosDiff (expSet A)).card≤(cofactors A).card := by
  have hsub : intPosDiff (expSet A)⊆(cofactors A).image (valuation A) := by
    intro z hz
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨a/a.gcd b,
      Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩,
      gcd_valuation A (hA a ha) (hA b hb)⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

def restrictReal (I:Finset ι) (x:ZVec ι) : SideP I→ℝ :=
  fun i↦(x i.val:ℝ)

lemma masked_card_le_restrict (F:Finset (ZVec ι)) (I:Finset ι) :
    (F.image (mask I)).card≤(F.image (restrictReal I)).card := by
  apply Finset.card_le_card_of_injOn (restrictReal I)
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_image.mpr ⟨y,hy,?_⟩
    funext i
    simp [restrictReal,mask,i.property]
  · intro x hx y hy h
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    funext i
    by_cases hi:i∈I
    · have hh := congrFun h ⟨i,hi⟩
      change ((mask I u) i:ℝ)=((mask I v) i:ℝ) at hh
      exact_mod_cast hh
    · simp [mask,hi]

lemma posDiff_restrict_card_le (F:Finset (ZVec ι)) (I:Finset ι) :
    (posDiff (F.image (restrictReal I))).card≤(intPosDiff F).card := by
  have hsub : posDiff (F.image (restrictReal I))⊆(intPosDiff F).image (restrictReal I) := by
    intro z hz
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨zpd u v,
      Finset.mem_image.mpr ⟨(u,v),Finset.mem_product.mpr ⟨hu,hv⟩,rfl⟩,?_⟩
    funext i
    unfold restrictReal pdiff zpd
    by_cases h:v i.val ≤ u i.val
    · rw [max_eq_left (sub_nonneg.mpr h),Int.cast_sub,max_eq_left]
      apply sub_nonneg.mpr
      change (v i.val:ℝ)≤(u i.val:ℝ)
      exact_mod_cast h
    · have hh : u i.val ≤ v i.val := le_of_not_ge h
      rw [max_eq_right (sub_nonpos.mpr hh),Int.cast_zero,max_eq_right]
      apply sub_nonpos.mpr
      change (u i.val:ℝ)≤(v i.val:ℝ)
      exact_mod_cast hh
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

lemma cofactors_nonempty {A:Finset ℕ} (hA:A.Nonempty) : (cofactors A).Nonempty := by
  obtain ⟨a,ha⟩ := hA
  exact ⟨a/a.gcd a,Finset.mem_image.mpr ⟨(a,a),Finset.mem_product.mpr ⟨ha,ha⟩,rfl⟩⟩

lemma cofactors_mono {A B:Finset ℕ} (h:A⊆B) : cofactors A⊆cofactors B :=
  Finset.image_subset_image (Finset.product_subset_product h h)

lemma bigS_sqrt_large {s:ℝ} (hs:BigS≤s) : (64000:ℝ)≤Real.sqrt s := by
  have h : (64000:ℝ)^2≤BigS := by norm_num [BigS]
  have hh := Real.sqrt_le_sqrt (h.trans hs)
  simpa [show (0:ℝ)≤64000 by norm_num] using hh

/-- Actual positive-integer cofactor lower bound, on the logarithmic scale. -/
theorem positive_cofactor_log (A:Finset ℕ) (hA:∀a∈A,0<a)
    (hbig:BigS≤lnCard A) :
    lnCard A/2+Real.sqrt (lnCard A)/16000≤lnCard (cofactors A) := by
  have hAn : A.Nonempty := Finset.card_pos.mp (by
    by_contra h
    have hz : A.card=0 := by omega
    unfold lnCard at hbig
    simp [hz] at hbig
    have := bigS_ge_one
    linarith)
  let F := expSet A
  have hcF : F.card=A.card := expSet_card A hA
  have hF : F.Nonempty := Finset.card_pos.mp (by rw [hcF];exact hAn.card_pos)
  let n : ℝ := A.card
  let Q : ℝ := (cofactors A).card
  have hn : 0<n := card_pos_real hAn
  have hQ : 0<Q := card_pos_real (cofactors_nonempty hAn)
  let K : ℝ := Q^2/n
  have hdiff : ((intDiff F).card:ℝ)≤Q^2 := by
    unfold Q
    exact_mod_cast (intDiff_card_upper F).trans
      (Nat.pow_le_pow_left (exp_posdiff_card_le A hA) 2)
  have hnQ : n≤Q^2 := by
    have hh : (F.card:ℝ)≤(intDiff F).card := by exact_mod_cast intDiff_card_lower F hF
    rw [hcF] at hh
    exact hh.trans hdiff
  have hK : 1≤K := (le_div_iff₀ hn).mpr (by simpa using hnQ)
  have hKp : 0<K := by linarith
  have hDiffK : ((intDiff F).card:ℝ)≤K*F.card := by
    rw [hcF]
    have h : K*n=Q^2 := by unfold K;field_simp [hn.ne']
    change _≤K*n
    rwa [h]
  let s := Real.log n
  let t := Real.log K
  have hs : BigS≤s := hbig
  have hs₁ : 1≤s := bigS_ge_one.trans hs
  have ht : 0≤t := Real.log_nonneg hK
  have hlogQ : Real.log Q=(s+t)/2 := by
    unfold t K
    rw [Real.log_div (by positivity) hn.ne',Real.log_pow]
    norm_num
    unfold s
    ring
  have hrootbig := bigS_sqrt_large hs
  have hrootn := Real.sqrt_nonneg s
  have hroot2 := Real.sq_sqrt (show 0≤s by linarith)
  suffices hT : Real.sqrt s/8000≤t by
    change s/2+Real.sqrt s/16000≤Real.log Q
    rw [hlogQ]
    linarith
  by_cases hTbig:Real.sqrt s≤t+1
  · linarith
  obtain ⟨I,hI,hsize⟩ := small_projection F hF hK hDiffK
  let B := F.image (restrictReal I)
  have hB : B.Nonempty := hF.image _
  have hBsize : n≤4*K*B.card := by
    rw [hcF] at hsize
    exact hsize.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast masked_card_le_restrict F I) (by positivity))
  have hBn : B.card≤A.card := by rw [←hcF];exact Finset.card_image_le
  have hBdiff : (posDiff B).card≤(cofactors A).card :=
    (posDiff_restrict_card_le F I).trans (exp_posdiff_card_le A hA)
  have hBlog : s-t-Real.log 4≤lnCard B := by
    have h := Real.log_le_log hn hBsize
    rw [Real.log_mul (by positivity) (by exact_mod_cast hB.card_pos.ne'),
        Real.log_mul (by norm_num) hKp.ne'] at h
    unfold s t lnCard
    linarith
  let d := Fintype.card (SideP I)
  have hdI : d=I.card := Fintype.card_coe _
  by_cases hd0:d=0
  · have hEmpty : IsEmpty (SideP I) := Fintype.card_eq_zero_iff.mp hd0
    have hB1 : B.card=1 := by
      obtain ⟨b,hb⟩ := hB
      have h : B={b} := by
        ext v
        simp only [Finset.mem_singleton]
        exact ⟨fun _↦funext fun i↦(hEmpty.false i).elim,fun e↦e.symm ▸ hb⟩
      simp [h]
    unfold lnCard at hBlog
    rw [hB1,Nat.cast_one,Real.log_one,log4_eq] at hBlog
    nlinarith [log2_bounds.2]
  have hd : 0<d := Nat.pos_of_ne_zero hd0
  have hdim : (d:ℝ)≤80*(t+1)+1 := by
    rw [hdI]
    have hdiv : Real.log K/Real.log 2≤2*t := by
      change t/Real.log 2≤2*t
      apply (div_le_iff₀ log2_pos).mpr
      nlinarith [mul_nonneg ht (show 0≤2*Real.log 2-1 by linarith [log2_bounds.1])]
    have hI' : (I.card:ℝ)≤2+2*(Real.log K/Real.log 2) := by
      calc
        _ ≤ 2+2*Real.log K/Real.log 2 := hI
        _ = _ := by ring
    linarith
  obtain ⟨b,hb,hgrowth⟩ := growth_dimension d (SideP I) rfl hd B hB
  have hupper : localLog B b≤Real.log Q :=
    (local_le_posDiff hb).trans (lnCard_le_of_card_le (pd_nonempty hB) hBdiff)
  have hA := alpha_bounds hd
  have hmul := mul_le_mul_of_nonneg_left hBlog (show 0≤alpha d by linarith)
  have hin : delta d*s≤(17*alpha d+1/2)*(t+1)+
      32*(d:ℝ)*Real.log 2+32*(Real.log (2*(d:ℝ))/Real.log 2)*R B.card := by
    rw [hlogQ] at hupper
    have hG := hgrowth.trans hupper
    have hcost : alpha d*Real.log 4≤2*alpha d := by
      rw [log4_eq]
      have hh := mul_le_mul_of_nonneg_left
        (show 2*Real.log 2≤2 by linarith [log2_bounds.2])
        (show 0≤alpha d by linarith)
      linarith
    unfold alpha at hG hmul hA hcost ⊢
    unfold loss at hG
    nlinarith [mul_nonneg ht (show 0≤delta d by exact (delta_pos hd).le)]
  have hlogB : Real.log (B.card:ℝ)≤2*s := by
    have hh := log_nat_le hB.card_pos hBn
    change Real.log (B.card:ℝ)≤s at hh
    linarith
  have hsmall : t+1<Real.sqrt s := lt_of_not_ge hTbig
  have hscalar := scalar_sqrtlog hd hs (show 0≤t+1 by linarith)
    hsmall hdim (R_nonneg B.card) (Z_bound_from_log hB.card_pos hs₁ hlogB) hin
  linarith

#print axioms positive_cofactor_log

end
end Erdos539Sharp
