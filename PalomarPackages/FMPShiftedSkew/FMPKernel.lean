module
public import FMPPrefix
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
@[expose] public section
namespace FMP
noncomputable section
open Finset
set_option linter.unusedSectionVars false

def rankGT (P:Finset ℕ) (v:ℕ):ℕ := (P.filter (fun u=>v<u)).card

def tailFam (L:ℕ→ℕ) (r n j:ℕ) : Finset (Finset ℕ) := by
  classical
  exact (Ioo 0 j).powerset.filter (fun P =>
    P.card≤n-(r+2) ∧ ∀ v∈P,v≤L (r+2+rankGT P v))

def prefixFam (L M:ℕ→ℕ) (r j:ℕ):Finset (ℕ×Finset ℕ) := by
  classical
  exact (Icc 1 r ×ˢ (Ioc j (L 0)).powerset).filter (fun p =>
    M (r-1)≤j ∧ p.2.card=r-p.1 ∧
    ∀ v∈p.2, M (p.1+rankGT p.2 v-1)≤v ∧ v≤L (p.1+rankGT p.2 v+1))

theorem tail_card_bound (L:ℕ→ℕ) (r n j:ℕ) :
    (tailFam L r n j).card≤2^(j-1) := by
  classical
  unfold tailFam
  refine (card_le_card (filter_subset _ _)).trans ?_
  rw [card_powerset]
  simp

theorem prefix_bounds (L M:ℕ→ℕ) (r j:ℕ) (p:ℕ×Finset ℕ)
    (hp:p∈prefixFam L M r j) :
    1≤p.1 ∧ p.1≤r ∧ M (r-1)≤j ∧ p.2⊆Ioc j (L 0) ∧ p.2.card=r-p.1 ∧
    ∀v∈p.2,M (p.1+rankGT p.2 v-1)≤v ∧ v≤L (p.1+rankGT p.2 v+1) := by
  classical
  unfold prefixFam at hp
  obtain ⟨hm,hrest⟩:=mem_filter.mp hp
  obtain ⟨hi,hP⟩:=mem_product.mp hm
  obtain ⟨h1,h2⟩:=mem_Icc.mp hi
  exact ⟨h1,h2,hrest.1,mem_powerset.mp hP,hrest.2⟩

theorem rankGT_of_min_high (P:Finset ℕ) (b:ℕ)
    (hH:(P.filter (fun v=>b<v)).Nonempty) :
    let H:=P.filter (fun v=>b<v)
    let v:=H.min' hH
    rankGT P v=H.card-1 := by
  classical
  dsimp only
  let H:=P.filter (fun v=>b<v)
  let v:=H.min' hH
  have hv:v∈H:=min'_mem H hH
  have hb:b<v:=(mem_filter.mp hv).2
  have hEq:P.filter (fun u=>v<u)=H.erase v:=by
    ext u
    constructor
    · intro hu
      obtain ⟨hu,huv⟩:=mem_filter.mp hu
      exact mem_erase.mpr ⟨ne_of_gt huv,mem_filter.mpr ⟨hu,hb.trans huv⟩⟩
    · intro hu
      obtain ⟨hne,hu⟩:=mem_erase.mp hu
      exact mem_filter.mpr ⟨(mem_filter.mp hu).1,lt_of_le_of_ne (min'_le H u hu) (Ne.symm hne)⟩
  rw [rankGT,hEq,card_erase_of_mem hv]

theorem prefix_nested (L M:ℕ→ℕ) (hL:Antitone L) (r j:ℕ)
    (p:ℕ×Finset ℕ) (hp:p∈prefixFam L M r j)
    (i':ℕ) (hi:p.1<i') (hi':i'≤r) :
    r-i'+1≤(p.2.filter (fun v=>v≤L i')).card := by
  classical
  have hbound:=prefix_bounds L M r j p hp
  let H:=p.2.filter (fun v=>L i'<v)
  have hH : H.card≤i'-p.1-1:=by
    by_cases hn:H.Nonempty
    · let v:=H.min' hn
      have hv:v∈H:=min'_mem _ _
      have hvP:v∈p.2:=(mem_filter.mp hv).1
      have hvL:L i'<v:=(mem_filter.mp hv).2
      have hr:rankGT p.2 v=H.card-1:=rankGT_of_min_high _ _ hn
      have hvbound: v≤L (p.1+rankGT p.2 v+1):=(hbound.2.2.2.2.2 v hvP).2
      have hlt:p.1+rankGT p.2 v+1<i':=by
        by_contra h
        have hle:i'≤p.1+rankGT p.2 v+1:=by omega
        exact (not_lt_of_ge (hvbound.trans (hL hle))) hvL
      have hpos:0<H.card:=card_pos.mpr hn
      omega
    · rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
      exact Nat.zero_le _
  have hparts := card_filter_add_card_filter_not (s:=p.2) (p:=fun v=>v≤L i')
  simp only [not_le] at hparts
  change (p.2.filter (fun v=>v≤L i')).card+H.card=p.2.card at hparts
  have hcard:=hbound.2.2.2.2.1
  omega

theorem prefix_family_weight (L M:ℕ→ℕ) (hL:Antitone L) (r j:ℕ)
    (hj:1≤j) (hj':j≤L (r+1)) (x:ℝ) (hx:0≤x) (hx':x≤1) :
    ∑ p∈prefixFam L M r j,x^(L p.1-(r-p.1)-1)*(1-x)^(r-p.1)≤x^(j-1) := by
  apply prefix_cylinder_sum (prefixFam L M r j) L r j (L 0) hj x hx hx'
  · intro p hp
    have h:=prefix_bounds L M r j p hp
    exact ⟨h.2.1,hj'.trans (hL (by omega : p.1≤r+1)),hL (Nat.zero_le _)⟩
  · intro p hp
    have h:=prefix_bounds L M r j p hp
    refine ⟨?_,h.2.2.2.2.1⟩
    intro v hv
    have hvj:j<v:=(mem_Ioc.mp (h.2.2.2.1 hv)).1
    have hV: v≤L (p.1+rankGT p.2 v+1):=(h.2.2.2.2.2 v hv).2
    exact mem_Ioc.mpr ⟨hvj,hV.trans (hL (by omega))⟩
  · intro p hp i' hit hi'
    exact prefix_nested L M hL r j p hp i' hit hi'

def freeTail (L:ℕ→ℕ) (r n:ℕ) (x:ℝ):ℝ :=
  ∑ k∈range (L (r+1)),((tailFam L r n (k+1)).card:ℝ)*x^k

def fixedTail (L M:ℕ→ℕ) (r n:ℕ) (x:ℝ):ℝ :=
  ∑ k∈range (L (r+1)),((tailFam L r n (k+1)).card:ℝ)*
    (∑ p∈prefixFam L M r (k+1),x^(L p.1-(r-p.1)-1)*(1-x)^(r-p.1))

theorem fixed_le_free (L M:ℕ→ℕ) (hL:Antitone L) (r n:ℕ)
    (x:ℝ) (hx:0≤x) (hx':x≤1) :
    fixedTail L M r n x≤freeTail L r n x := by
  unfold fixedTail freeTail
  apply sum_le_sum
  intro k hk
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simpa using prefix_family_weight L M hL r (k+1) (by omega) (by simpa using mem_range.mp hk) x hx hx'

theorem fixedTail_nonneg (L M:ℕ→ℕ) (r n:ℕ) (x:ℝ) (hx:0≤x) (hx':x≤1) :
    0≤fixedTail L M r n x := by
  unfold fixedTail
  apply sum_nonneg
  intro k hk
  apply mul_nonneg (Nat.cast_nonneg _)
  apply sum_nonneg
  intro p hp
  exact mul_nonneg (pow_nonneg hx _) (pow_nonneg (by linarith) _)

theorem freeTail_geometric_bound (L:ℕ→ℕ) (r n:ℕ) (x:ℝ) (hx:0≤x)
    (hxhalf:x≤1/2) : (1-2*x)*freeTail L r n x≤1 := by
  have hF : freeTail L r n x≤∑ k∈range (L (r+1)),(2*x)^k:=by
    unfold freeTail
    apply sum_le_sum
    intro k hk
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hx _)
    exact_mod_cast (show (tailFam L r n (k+1)).card≤2^k from by simpa using tail_card_bound L r n (k+1))
  have hh:=mul_le_mul_of_nonneg_left hF (show 0≤1-2*x by linarith)
  have hg: (1-2*x)*(∑ k∈range (L (r+1)),(2*x)^k)=1-(2*x)^(L (r+1)):=by
    induction L (r+1) with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,mul_add,ih,pow_succ]
      ring
  rw [hg] at hh
  exact hh.trans (sub_le_self _ (pow_nonneg (by positivity) _))

def betaKernel (L M:ℕ→ℕ) (r n:ℕ) (x:ℝ):ℝ :=
  1+(2*x-1)*(freeTail L r n x-fixedTail L M r n x)

theorem betaKernel_nonneg (L M:ℕ→ℕ) (hL:Antitone L) (r n:ℕ)
    (x:ℝ) (hx:0≤x) (hx':x≤1) : 0≤betaKernel L M r n x := by
  unfold betaKernel
  by_cases h:1/2≤x
  · have hd:0≤freeTail L r n x-fixedTail L M r n x:=sub_nonneg.mpr (fixed_le_free L M hL r n x hx hx')
    have hmul:=mul_nonneg (show 0≤2*x-1 by linarith) hd
    linarith
  · have hF:=freeTail_geometric_bound L r n x hx (le_of_lt (not_le.mp h))
    have hD:=fixedTail_nonneg L M r n x hx hx'
    have hprod:=mul_nonneg (show 0≤1-2*x by linarith) hD
    linarith

theorem betaKernel_ge_one (L M:ℕ→ℕ) (hL:Antitone L) (r n:ℕ)
    (x:ℝ) (hx:1/2≤x) (hx':x≤1) : 1≤betaKernel L M r n x := by
  unfold betaKernel
  have hd:0≤freeTail L r n x-fixedTail L M r n x:=sub_nonneg.mpr (fixed_le_free L M hL r n x (by linarith) hx')
  have hmul:=mul_nonneg (show 0≤2*x-1 by linarith) hd
  linarith

#print axioms betaKernel_nonneg
#print axioms betaKernel_ge_one
end
end FMP
