import GeoSwapWF
import Mathlib.Algebra.Order.Floor.Semiring
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklGeo
open FranklWeighted FranklJoinImage

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

def rate (F : Finset (Finset V)) (x : V) : ℝ :=
  (((F.filter (fun A=>x∈A)).card):ℝ)/F.card

theorem rate_le_one (F : Finset (Finset V)) (hF : F.Nonempty) (x:V) :
    rate F x ≤ 1 := by
  unfold rate
  rw [div_le_one (by exact_mod_cast Finset.card_pos.mpr hF)]
  exact_mod_cast Finset.card_filter_le F _

def src (H : Finset V) (z : V) (i : I) : Extra I H → V
  | Sum.inl x => if x∈H then z else x
  | Sum.inr (j,x) => if j=i then x.val else z

theorem rate_swapped (F : Finset (Finset V)) (H : Finset V) (z : V) (i : I) (x : Extra I H) :
    rate (swapped F H z i) x = rate F (src H z i x) := by
  have hbit (A:Finset V) : swapBit H z i A x ↔ src H z i x ∈ A := by
    cases x with
    | inl x => by_cases h : x∈H <;> simp [src,swapBit,h]
    | inr x => obtain ⟨j,x⟩:=x; by_cases h : j=i <;> simp [src,swapBit,h]
  have hh : (swapped F H z i).filter (fun A=>x∈A) =
      (F.filter (fun A=>src H z i x∈A)).image (swapRow H z i) := by
    ext R
    simp [swapped,Finset.mem_image]
    constructor
    · rintro ⟨⟨A,hA,rfl⟩,hx⟩
      exact ⟨A,⟨hA,(hbit A).1 ((mem_swap H z i A x).1 hx)⟩,rfl⟩
    · rintro ⟨A,⟨hA,hx⟩,rfl⟩
      exact ⟨⟨A,hA,rfl⟩,(mem_swap H z i A x).2 ((hbit A).2 hx)⟩
  simp only [rate,hh,swapped_card,Finset.card_image_of_injective _ (swap_inj H z i)]

/-- Choose a finite sample of equal-rank fibres such that its nonmarker
fraction is below the geometric contraction threshold and its private
marginals are strictly below c, with one exceptional source per role. -/
theorem choose_counts (c p L d : ℝ) (hc:0<c) (hc1:c<1) (hp:0≤p) (hpc:p<c)
    (hL:0<L) (hd:0≤d) (hineq : d*(1-c)<L*(c-p)) :
    ∃ b n : ℕ, 0<n ∧ n≤b ∧
      ((n:ℝ)/b)*(1+d/L)<1 ∧
      1<c*b ∧ (b:ℝ)-n*(1-p)+1<c*b := by
  let lo := (1-c)/(1-p)
  let hi := L/(L+d)
  have hp1 : 0<1-p := by linarith
  have hLd : 0<L+d := by linarith
  have hbetween : lo<hi := by
    dsimp [lo,hi]
    rw [div_lt_div_iff₀ hp1 hLd]
    nlinarith
  let q := (lo+hi)/2
  have hlo : 0<lo := div_pos (by linarith) hp1
  have hhi : hi≤1 := (div_le_one hLd).2 (by linarith)
  have hqlo : lo<q := by dsimp [q]; linarith
  have hqhi : q<hi := by dsimp [q]; linarith
  have hq : 0<q := hlo.trans hqlo
  have hq1 : q<1 := hqhi.trans_le hhi
  let δ := c-1+q*(1-p)
  have hδ : 0<δ := by
    have h := (div_lt_iff₀ hp1).1 hqlo
    dsimp [δ]; linarith
  obtain ⟨b,hb⟩ := exists_nat_gt (max (2/δ) (max (1/c) (1/q)))
  have hbδ : 2/δ<(b:ℝ) := (le_max_left _ _).trans_lt hb
  have hbc : 1/c<(b:ℝ) := (le_max_left _ _).trans ((le_max_right _ _)) |>.trans_lt hb
  have hbq : 1/q<(b:ℝ) := (le_max_right _ _).trans ((le_max_right _ _)) |>.trans_lt hb
  have hbpos : 0<(b:ℝ) := (div_pos zero_lt_one hc).trans hbc
  let n := ⌊q*b⌋₊
  have hnlo : q*b < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hnhi : (n:ℝ)≤q*b := Nat.floor_le (by positivity)
  have hnpos : 0<n := Nat.floor_pos.mpr (by have := (div_lt_iff₀ hq).mp hbq; nlinarith)
  have hnb : n≤b := by
    have hh : (n:ℝ)≤b := hnhi.trans (by nlinarith)
    exact_mod_cast hh
  have hnc : (n:ℝ)/b≤q := (div_le_iff₀ hbpos).2 hnhi
  have hqq : q*(1+d/L)<1 := by
    have h := (lt_div_iff₀ hLd).1 hqhi
    have hh : 0<L := hL
    have heq : q*(1+d/L)=q*(L+d)/L := by field_simp
    rw [heq,div_lt_one hL]
    exact h
  refine ⟨b,n,hnpos,hnb,(mul_le_mul_of_nonneg_right hnc (by positivity)).trans_lt hqq,?_,?_⟩
  · have := (div_lt_iff₀ hc).1 hbc
    nlinarith
  · have h := (div_lt_iff₀ hδ).1 hbδ
    have hh := mul_lt_mul_of_pos_right hnlo hp1
    dsimp [δ] at h
    nlinarith

def markerSwap (F : Finset (Finset V)) (H : Finset V) (z : V) (T : Finset I) (i : I) : Finset (Finset (Extra I H)) :=
  if i∈T then swapped F H z i else {Finset.univ}

theorem markerSwap_profile (F : Finset (Finset V)) (hF:F.Nonempty) (H:Finset V) (z:V)
    (T:Finset I) (p:ℝ) (hp:0≤p) (hz:rate F z≤p)
    (hrare : ∀ x∉H,rate F x≤p) (x:Extra I H) :
    (∑ i:I,rate (markerSwap F H z T i) x) ≤
      (Fintype.card I:ℝ)-(T.card:ℝ)*(1-p)+1 := by
  classical
  let q (i : I) : ℝ := if i∈T then p else 1
  have hq : ∑ i:I,q i = (Fintype.card I:ℝ)-(T.card:ℝ)*(1-p) := by
    have h (i:I) : q i = 1-(if i∈T then (1-p) else 0) := by by_cases hi:i∈T <;> simp [q,hi]
    simp only [h,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,←Finset.sum_filter]
    simp
    ring
  rw [←hq]
  cases x with
  | inl x =>
    have hh (i : I) : rate (markerSwap F H z T i) (Sum.inl x)≤q i := by
      by_cases hi : i∈T
      · simp [markerSwap,hi,q,rate_swapped,src]
        by_cases hx:x∈H
        · simpa [hx] using hz
        · simpa [hx] using hrare x hx
      · simpa [markerSwap,hi,q] using rate_le_one ({Finset.univ}:Finset (Finset (Extra I H))) (by simp) (Sum.inl x)
    exact (Finset.sum_le_sum (fun i _=>hh i)).trans (by linarith)
  | inr y =>
    obtain ⟨j,x⟩ := y
    have hh (i : I) : rate (markerSwap F H z T i) (Sum.inr (j,x))≤q i+(if i=j then 1 else 0) := by
      by_cases hi : i∈T
      · simp only [markerSwap,hi,ite_true,rate_swapped]
        by_cases e:i=j
        · subst i; simp [q,hi,src]
          have := rate_le_one F hF x.val
          linarith
        · simp [q,hi,src,e,Ne.symm e,hz]
      · have h := rate_le_one ({Finset.univ}:Finset (Finset (Extra I H))) (by simp) (Sum.inr (j,x))
        simp [markerSwap,hi,q]
        split_ifs <;> linarith
    calc
      _ ≤ ∑ i:I,(q i+(if i=j then 1 else 0)) := Finset.sum_le_sum (fun i _=>hh i)
      _ = _ := by simp [Finset.sum_add_distrib]

/-- Main quantitative propagation: every universal frequency threshold c
forces logarithmically many ground elements above any smaller threshold p. -/
theorem frequency_propagation (noEmpty:Bool) (c p : ℝ)
    (hc:0<c) (hc2:c≤1/2) (hp:0≤p) (hpc:p<c) (hu:UniformBound noEmpty c)
    (F:Finset (Finset V)) (hF:UnionClosed F) (hnt:NontrivialSupport F)
    :
    Real.log (F.card:ℝ) ≤
      (((Finset.univ : Finset V).filter (fun x=>p<rate F x)).card:ℝ) *
        Real.log 3 * (1-c)/(c-p) := by
  classical
  let H := (Finset.univ : Finset V).filter (fun x=>p<rate F x)
  let L := Real.log (F.card:ℝ)
  let d := (H.card:ℝ)*Real.log 3
  change L≤d*(1-c)/(c-p)
  have hd:0≤d := by dsimp [d]; positivity
  have hp1 : 0<c-p := by linarith
  by_contra fail
  push Not at fail
  have hineq : d*(1-c)<L*(c-p) := (div_lt_iff₀ hp1).mp fail
  have hL : 0<L := (div_nonneg (mul_nonneg hd (by linarith)) hp1.le).trans_lt fail
  have hn : F.Nonempty := by obtain ⟨A,hA,_⟩:=hnt; exact ⟨A,hA⟩
  have hN : 1<F.card := by
    have hh := (Real.log_pos_iff (by positivity : 0≤(F.card:ℝ))).1 hL
    exact_mod_cast hh
  have hrare (x:V) (hx:x∉H) : rate F x≤p := by
    dsimp [H] at hx; exact le_of_not_gt (by simpa using hx)
  by_cases hr : ∃ z:V,z∉H
  · obtain ⟨z,hz⟩ := hr
    obtain ⟨b,n,hnpos,hnb,hcontract,hsel0,hprofile0⟩ :=
      choose_counts c p L d hc (by linarith) hp hpc hL hd hineq
    let T : Finset (Fin b) := Finset.univ.filter (fun i=>i.val<n)
    have ht : T.card=n := by
      dsimp [T]; rw [Fin.card_filter_val_lt,min_eq_right hnb]
    have hT : T.Nonempty := Finset.card_pos.mp (by rwa [ht])
    let W := markerSwap F H z T
    let ε := min (c*b-1) (c*b-((b:ℝ)-n*(1-p)+1))
    have heps : 0<ε := lt_min (by linarith) (by linarith)
    have huc (i:Fin b) : UnionClosed (W i) := by
      by_cases hi:i∈T
      · simpa [W,markerSwap,hi] using swapped_uc F H z i hF
      · simp [W,markerSwap,hi,UnionClosed]
    have hne (i:Fin b) : (W i).Nonempty := by
      by_cases hi:i∈T
      · simp [W,markerSwap,hi,swapped,hn]
      · simp [W,markerSwap,hi]
    have hwrank (i:Fin b) (hi:i∈T) : (W i).card=F.card := by simp [W,markerSwap,hi,swapped_card]
    have hwmark (i:Fin b) (hi:i∉T) : W i={Finset.univ} := by simp [W,markerSwap,hi]
    have hcross (S:Finset (Fin b)) (hS:S.Nonempty) (hST:S⊆T) :
        Real.log ((cross W S).card:ℝ) ≤ L+((S.card:ℝ)-1)*d := by
      have hcard : 0<S.card := Finset.card_pos.mpr hS
      by_cases hs:S.card=1
      · obtain ⟨i,he⟩:=Finset.card_eq_one.mp hs
        rw [he,cross_single _ hne,hwrank i (hST (he ▸ Finset.mem_singleton_self i))]
        simp [L]
      · have h2:1<S.card := by omega
        have he : cross W S=cross (swapped F H z) S := by
          ext X
          simp only [mem_cross]
          constructor
          · rintro ⟨a,rfl⟩
            let v (i:Fin b) : ↥(swapped F H z i) := if hi:i∈S then
              ⟨(a i).val,by simpa [W,markerSwap,hST hi] using (a i).prop⟩
              else ⟨swapRow H z i hn.choose,Finset.mem_image.mpr ⟨_,hn.choose_spec,rfl⟩⟩
            refine ⟨v,?_⟩
            ext x; simp only [Finset.mem_biUnion]
            constructor
            · rintro ⟨i,hi,hx⟩; exact ⟨i,hi,by simpa [v,hi] using hx⟩
            · rintro ⟨i,hi,hx⟩; exact ⟨i,hi,by simpa [v,hi] using hx⟩
          · rintro ⟨a,rfl⟩
            let v (i:Fin b) : ↥(W i) := if hi:i∈S then
              ⟨(a i).val,by simp [W,markerSwap,hST hi,(a i).prop]⟩
              else ⟨(hne i).choose,(hne i).choose_spec⟩
            refine ⟨v,?_⟩
            ext x; simp only [Finset.mem_biUnion]
            constructor
            · rintro ⟨i,hi,hx⟩; exact ⟨i,hi,by simpa [v,hi] using hx⟩
            · rintro ⟨i,hi,hx⟩; exact ⟨i,hi,by simpa [v,hi] using hx⟩
        have hbound := swapped_cross_rank F hF H z S h2
        rw [←he] at hbound
        have hpow := Nat.pow_le_pow_left (pow_two_sub_le_three S.card hcard) H.card
        have hh : (cross W S).card≤F.card*3^((S.card-1)*H.card) := by
          rw [pow_mul]
          exact hbound.trans (Nat.mul_le_mul_left _ hpow)
        have hlog := Real.log_le_log (show 0<((cross W S).card:ℝ) by exact_mod_cast Finset.card_pos.mpr (cross_nonempty W hne S)) (show ((cross W S).card:ℝ)≤((F.card*3^((S.card-1)*H.card):ℕ):ℝ) by exact_mod_cast hh)
        rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow] at hlog
        rw [Nat.cast_mul,Nat.cast_sub (show 1≤S.card by omega),Nat.cast_one] at hlog
        dsimp [d,L]
        norm_num at hlog
        nlinarith
    have hmargin : ∀ x:Extra (Fin b) H, (∑ i:Fin b,(((W i).filter (fun A=>x∈A)).card:ℝ)/(W i).card)+ε≤c*Fintype.card (Fin b) := by
      intro x
      have h := markerSwap_profile F hn H z T p hp (hrare z hz) hrare x
      rw [Fintype.card_fin,ht] at h
      change (∑ i:Fin b,rate (W i) x)+ε≤_
      rw [Fintype.card_fin]
      have he := min_le_right (c*b-1) (c*b-((b:ℝ)-n*(1-p)+1))
      nlinarith
    have hsel : 1+ε≤c*Fintype.card (Fin b) := by
      rw [Fintype.card_fin]
      have he := min_le_left (c*b-1) (c*b-((b:ℝ)-n*(1-p)+1))
      linarith
    have hc' : ((T.card:ℝ)/Fintype.card (Fin b))*(1+d/Real.log (F.card:ℝ))<1 := by
      rw [ht,Fintype.card_fin]; exact hcontract
    obtain ⟨k,huc',hnt',hE',hfreq⟩ := marker_counterexample c ε d hc heps hd W T F.card hN hT huc hne hwrank hwmark hcross hc' hsel hmargin
    obtain ⟨i,hi⟩ := @hu _ inferInstance (@instDecidableEqSum _ _ inferInstance inferInstance) _ huc' hnt' (fun _=>hE')
    exact (not_lt_of_ge hi) (hfreq i)
  · have he : H=Finset.univ := by ext x; simp; by_contra hh; exact hr ⟨x,hh⟩
    have hcard : F.card≤2^Fintype.card V := by simpa using Finset.card_le_univ F
    have hlog := Real.log_le_log (show 0<(F.card:ℝ) by exact_mod_cast Finset.card_pos.mpr hn) (show (F.card:ℝ)≤((2^Fintype.card V:ℕ):ℝ) by exact_mod_cast hcard)
    rw [Nat.cast_pow,Real.log_pow] at hlog
    have h3 : Real.log 2≤Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
    have hh : L≤d := by dsimp [L,d]; rw [he,Finset.card_univ]; exact hlog.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    have hc' : c-p≤1-c := by linarith
    have h := mul_le_mul_of_nonneg_left hc' hd
    nlinarith [mul_le_mul_of_nonneg_right hh hp1.le]

/-- A quantitative kth-frequency boundary stated without sorting:
if at most k roles have frequency greater than p, then p is close to c
as the number of distinct rows grows. -/
theorem kth_frequency_bound (noEmpty:Bool) (c p : ℝ)
    (hc:0<c) (hc2:c≤1/2) (hp:0≤p) (hu:UniformBound noEmpty c)
    (F:Finset (Finset V)) (hF:UnionClosed F) (hnt:NontrivialSupport F)
    (hN:1<F.card) (k:ℕ)
    (hk:((Finset.univ : Finset V).filter (fun x=>p<rate F x)).card≤k) :
    c-(k:ℝ)*Real.log 3*(1-c)/Real.log (F.card:ℝ)≤p := by
  have hL : 0<Real.log (F.card:ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hd : 0≤(k:ℝ)*Real.log 3*(1-c) := mul_nonneg (by positivity) (by linarith)
  by_cases hpc:p<c
  · have hh := frequency_propagation noEmpty c p hc hc2 hp hpc hu F hF hnt
    have hcp : 0<c-p := by linarith
    have h := (le_div_iff₀ hcp).mp hh
    have hlog3 : 0≤Real.log 3*(1-c) := mul_nonneg (by positivity) (by linarith)
    have hk' : (((Finset.univ : Finset V).filter (fun x=>p<rate F x)).card:ℝ)≤k := by exact_mod_cast hk
    have hm := mul_le_mul_of_nonneg_right hk' hlog3
    have ht : (c-p)*Real.log (F.card:ℝ) ≤ (k:ℝ)*Real.log 3*(1-c) := by nlinarith
    have he := (le_div_iff₀ hL).mpr ht
    linarith
  · linarith [div_nonneg hd hL.le]

#print axioms kth_frequency_bound
#print axioms frequency_propagation
end FranklGeo
