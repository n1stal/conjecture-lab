/- Modified Apache-2.0 LTS certificate, original proof credited to @gdyan2022.
Original proofs/Erdos272.erdos_272.variants.szabo.lean from
lefttosolve2/open-math-agents; SHA256 8035b4e8e8c9713c6f793037018b3e39b9783483cb53ff2be21c933cfc2b49a6.
Reuse the exact original finite rational box trees, with an independently
checked stronger slack 1/10000000 at every nonempty leaf. Preserve upstream
license/immutable commit on distribution.
-/
module
public import LicensedNearMax

@[expose] public section
namespace Erdos272Licensed
open Finset Filter Asymptotics Szabo272
open Real (log)
private abbrev Zt:=Erdos272.IsArithInterSet
private abbrev Zf:=Finset
private theorem Za {α:Type*} {s:Finset α} {p:α->Prop} [DecidablePred p] {a:α}:a∈s.filter p↔a∈s/\p a:=Finset.mem_filter
private theorem Zb {α:Type*} [Preorder α] [LocallyFiniteOrder α] {a b x:α}:x∈Finset.Icc a b↔a≤ x/\x≤ b:=Finset.mem_Icc
private theorem Zc {α:Type*} {a:α} {s:Finset α}:a∈(s:Set α)↔a∈s:=Finset.mem_coe
private theorem Zd {α:Type*} [DecidableEq α] {a:α} {s t:Finset α}:a∈s∪t↔a∈s\/a∈t:=Finset.mem_union
private theorem Ze {α:Type*} [DecidableEq α] {a:α} {s:Finset α} (t:Finset α):a∈s->a∈s∪t:=Finset.mem_union_left t
private theorem Zg {α:Type*} [DecidableEq α] {a:α} (s:Finset α) {t:Finset α}:a∈t->a∈s∪t:=Finset.mem_union_right s
private theorem Zh {α β:Type*} {s:Finset α} {t:Finset β} {p:α × β}:p∈s ×ˢ t↔p.1∈s/\p.2∈t:=Finset.mem_product
private theorem Zi {α β:Type*} [DecidableEq β] {f:α->β} {s:Finset α} {b:β}:b∈s.image f↔∃ a∈s,f a=b:=Finset.mem_image
private theorem Zj {α:Type*} {a b:α}:a∈({b}:Finset α)↔a=b:=Finset.mem_singleton
private theorem Zk {α:Type*} {s t:Finset α}:Disjoint s t↔∀ ⦃a⦄,a∈s->a∉t:=Finset.disjoint_left
private theorem Zl {α:Type*} (p:α->Prop) [DecidablePred p] (s:Finset α):s.filter p⊆s:=Finset.filter_subset p s
private theorem Zm {α:Type*} {s t:Finset α} (h:s⊆t):s.card≤ t.card:=Finset.card_le_card h
private theorem Zn {α:Type*} [DecidableEq α] {a:α} {s t:Finset α}:a∈s∩t↔a∈s/\a∈t:=Finset.mem_inter
private theorem Zo {a b c:ℝ} (h:a≤ b) (hc:0≤ c):a*c≤ b*c:=mul_le_mul_of_nonneg_right h hc
private theorem Zp {a b c:ℝ} (h:b≤ c) (ha:0≤ a):a*b≤ a*c:=mul_le_mul_of_nonneg_left h ha
private theorem Zq {α:Type*} [DecidableEq α] {s t:Finset α} (h:Disjoint s t):(s∪t).card=s.card+t.card:=Finset.card_union_of_disjoint h
private theorem Zr {α:Type*} [DecidableEq α] {s₁ s₂:Finset α}:s₁⊆s₁∪s₂:=Finset.subset_union_left
private theorem Zs {α:Type*} [DecidableEq α] {s₁ s₂:Finset α}:s₂⊆s₁∪s₂:=Finset.subset_union_right
private theorem Zu {α:Type*} [DecidableEq α] {s₁ s₂ s₃:Finset α}:s₁⊆s₃->s₂⊆s₃->s₁∪s₂⊆s₃:=Finset.union_subset
private theorem Zw {α:Type*} [DecidableEq α] {a b:α} {s:Finset α}:a∈s.erase b↔a≠b/\a∈s:=Finset.mem_erase
private theorem Zx {α:Type*} [DecidableEq α] {a b:α} {s:Finset α}:a∈insert b s↔a=b\/a∈s:=Finset.mem_insert
private theorem Zy {α:Type*} {s t:Finset α}:s∈t.powerset↔s⊆t:=Finset.mem_powerset
private theorem Zz {α:Type*} {s t:Finset α} {n:ℕ}:s∈t.powersetCard n↔s⊆t/\s.card=n:=Finset.mem_powersetCard
private theorem Yb {α:Type*} [DecidableEq α] {s t:Finset α} (h:s⊆t):(t \ s).card+s.card=t.card:=Finset.card_sdiff_add_card_eq_card h
private theorem Yc {a b:ℕ} (k:ℕ) (h:a≤ b):a*k≤ b*k:=Nat.mul_le_mul_right k h
private theorem Yd (k:ℕ) {a b:ℕ} (h:a≤ b):k*a≤ k*b:=Nat.mul_le_mul_left k h
private theorem Ye {α:Type*} [DecidableEq α] {a:α} {s t:Finset α}:a∈s \ t↔a∈s/\a∉t:=Finset.mem_sdiff
private theorem Yf {α:Type*} [DecidableEq α] {s₁ s₂:Finset α}:s₁∩s₂⊆s₁:=Finset.inter_subset_left
private theorem Yg {α:Type*} [DecidableEq α] {s₁ s₂:Finset α}:s₁∩s₂⊆s₂:=Finset.inter_subset_right
private theorem Yh {α:Type*} [DecidableEq α] (s t:Finset α):(s∪t).card≤ s.card+t.card:=Finset.card_union_le s t
private theorem Yi {α:Type*} [LinearOrder α] {a b:α} (h:a≤ b):max a b=b:=max_eq_right h
private theorem Yj {α:Type*} [LinearOrder α] {a b:α} (h:b≤ a):min a b=b:=min_eq_right h
private theorem Yk {α:Type*} [LinearOrder α] {a b:α} (h:b≤ a):max a b=a:=max_eq_left h
private theorem Yl {α:Type*} [LinearOrder α] {a b:α} (h:a≤ b):min a b=a:=min_eq_left h
private theorem Ym {α:Type*} [LinearOrder α] (a b:α):a≤ max a b:=le_max_left a b
private theorem Yn {α:Type*} [LinearOrder α] (a b:α):b≤ max a b:=le_max_right a b
private theorem Yp {α:Type*} [LinearOrder α] (a b:α):min a b≤ a:=min_le_left a b
private theorem Yq {α:Type*} [LinearOrder α] (a b:α):min a b≤ b:=min_le_right a b
def CaseBBoundAt (bound:ℝ) (mod2:Bool) (m m1 y:ℝ):Prop :=
 let S_pc:ℝ:=if mod2 then 1235/1000 else 1645/1000
 let L2:ℝ:=if mod2 then 1/2 else max (1-y) y/2
 let pnc1:=fInt (1-y) m1
 let pnc2:=fInt L2 m
 let pnc3:=pnc3Sum m
 let pnc:=pnc1+pnc2+pnc3
 let c1:ℝ:=if 2*m1≤1-y then 1/4-m1^2/2 else 0
 let c2:ℝ:=if 1/2≤ m1 then (1-m1)^2/2 else 1/6
 let c3:ℝ:=y*(1-y)+(max 0 (1-2*y-m1))^2/2
 let c4:ℝ:=m1*y+(max 0 (1-y-m1))^2/2
 (mod2=true/\3/8+pnc≤bound) ∨
 ((m1-m1^2/2) +max ((43/100*y)^2/(114/100)) (y-y^2-(57/100)*m1+(57/200)*m1^2)*S_pc +pnc≤bound) ∨
 (max (m1-m1^2/2) (y-y^2)+pnc1+129/800≤bound) ∨
 ((m-m^2/2)+S_pc*y*(1-y)+pnc≤bound) ∨
 ((1+2*m-m^2)/4+(S_pc-1)*y*(1-y)+pnc≤bound) ∨
 (min ((1+2*m-m^2)/4) ((m-m^2/2)+y*(1-y))+pnc1+129/800≤bound) ∨
 ((m-m^2/2)+max (max c1 c2) (max c3 c4)+129/800≤bound)
/-- Only the final bound changes under monotonicity. -/
lemma CaseBBoundAt_mono {L U:ℝ}(hLU:L≤U){mod2:Bool}{m m1 y:ℝ}
    (h:CaseBBoundAt L mod2 m m1 y):CaseBBoundAt U mod2 m m1 y:=by
 rcases h with ⟨hb,h1⟩|h2|h3|h4|h5|h6|h7
 ·exact Or.inl ⟨hb,h1.trans hLU⟩
 ·exact Or.inr (Or.inl (h2.trans hLU))
 ·exact Or.inr (Or.inr (Or.inl (h3.trans hLU)))
 ·exact Or.inr (Or.inr (Or.inr (Or.inl (h4.trans hLU))))
 ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h5.trans hLU)))))
 ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h6.trans hLU))))))
 ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h7.trans hLU))))))

namespace CaseBCertStrict
open Szabo272.CaseBCert
open Szabo272.CaseBCert.CTree

/-- The numerator slack is the actual denominator of the associated bound
times 10^-7; multiplying by 10^7 keeps the checker entirely integral. -/
def strictGate (denom L R:Nat):Bool :=
  decide (10000000*L+denom*DD2≤10000000*R)

private lemma strictGate_real {denom L R:Nat}(h:strictGate denom L R=true):
    (L:ℝ)≤(R:ℝ)-(denom:ℝ)*(DD2:ℝ)/10000000:=by
  have hN:10000000*L+denom*DD2≤10000000*R:=of_decide_eq_true h
  have hR:(10000000:ℝ)*(L:ℝ)+(denom:ℝ)*(DD2:ℝ)≤10000000*(R:ℝ):=by
    exact_mod_cast hN
  linarith only [hR]
def strictBoxCheck (mod2:Bool) (m0 m1_0 y0 m_hi m1_hi y_hi tag:Nat):Bool :=if m0>m1_hi || m1_0+y0>DD then tag == 0
 else
  let m_hi:=min m_hi m1_hi
  let m1_0:=max m1_0 m0
  let m1_hi:=min m1_hi (DD-y0)
  let y_hi:=min y_hi (DD-m1_0)
  if m0>m_hi || m1_0>m1_hi || y0>y_hi then tag == 0
  else
   let S_num:Nat:=if mod2 then 247 else 329
   let L2_hi:Nat:=if mod2 then 13860 else (max (DD-y0) y_hi+1)/2
   let p1:=fInt4 (DD-y0) m1_0
   let p2:=fInt4 L2_hi m0
   let p3:=pnc3_4 m0
   let pnc:=p1+p2+p3
   let ym:=max y0 (min y_hi 13860)
   let y1y:=ym*(DD-ym)
   let m1c:=min m1_hi (DD-y0)
   let g4:=4*DD*m1c-2*m1c*m1c+fInt4 (DD-y0) m1c
   match tag with
   | 1=>mod2 && (strictGate 8 (2*pnc) DD2)
   | 2 =>
    (strictGate 2280000 (570000*(g4+p2+p3)+1849*S_num*y_hi*y_hi) (1140000*DD2)) &&
    (strictGate 80000 ((20000-57*S_num)*(4*DD*m1c-2*m1c*m1c)+20000*pnc+400*S_num*y1y) (40000*DD2))
   | 3=>(strictGate 800 (200*g4) (271*DD2)) && (strictGate 800 (200*(4*y1y+p1)) (271*DD2))
   | 4=>strictGate 800 (200*(4*DD*m_hi-2*m_hi*m_hi+fInt4 L2_hi m_hi+p1+p3)+4*S_num*y1y) (400*DD2)
   | 5=>strictGate 800 (200*(DD2+2*DD*m_hi-m_hi*m_hi+pnc)+4*(S_num-200)*y1y) (400*DD2)
   | 6 =>
    let cm:=min (DD2+2*DD*m_hi-m_hi*m_hi) (4*DD*m_hi-2*m_hi*m_hi+4*y1y)
    strictGate 800 (200*(cm+p1)) (271*DD2)
   | 7 =>
    let c1:=if 2*m1_0≤ DD-y0 then DD2-2*m1_0*m1_0 else 0
    let c2:=if DD≤2*m1_0 then 2*(DD-m1_0)*(DD-m1_0) else 512265600
    let r3:=if DD≤2*y0+m1_0 then 0 else DD-2*y0-m1_0
    let c3:=4*y1y+2*r3*r3
    let c4:=max (max (c4Term m1_0 y0) (c4Term m1_0 y_hi)) (max (c4Term m1_hi y0) (c4Term m1_hi y_hi))
    strictGate 800 (200*(4*DD*m_hi-2*m_hi*m_hi+max (max c1 c2) (max c3 c4))) (271*DD2)
   | _=>false
def strictCheckTree (mod2:Bool) (m0 m1_0 y0 m_hi m1_hi y_hi:Nat):CTree->Bool
 | L tag=>strictBoxCheck mod2 m0 m1_0 y0 m_hi m1_hi y_hi tag
 | N ax mid l r =>
  let m_hi:=min m_hi m1_hi
  let m1_0:=max m1_0 m0
  let m1_hi:=min m1_hi (DD-y0)
  let y_hi:=min y_hi (DD-m1_0)
  if ax == 0 then
   strictCheckTree mod2 m0 m1_0 y0 mid m1_hi y_hi l && strictCheckTree mod2 mid m1_0 y0 m_hi m1_hi y_hi r
  else if ax == 1 then
   strictCheckTree mod2 m0 m1_0 y0 m_hi mid y_hi l && strictCheckTree mod2 m0 mid y0 m_hi m1_hi y_hi r
  else
   strictCheckTree mod2 m0 m1_0 y0 m_hi m1_hi mid l && strictCheckTree mod2 m0 m1_0 mid m_hi m1_hi y_hi r
theorem strict_okF:strictCheckTree false 2310 2310 0 12474 27720 27720 treeF=true:=by decide
theorem strict_okT:strictCheckTree true 2310 2310 0 12474 27720 27720 treeT=true:=by decide
private lemma Q7 {a b c:ℝ} (hc:0≤ c):max a b/c=max (a/c) (b/c):=by
 rcases le_total a b with h|h
 ·rw[Yi h,Yi (div_le_div_of_nonneg_right h hc)]
 ·rw[Yk h,Yk (div_le_div_of_nonneg_right h hc)]
private lemma Wl {a b c:ℝ} (hc:0≤ c):min a b/c=min (a/c) (b/c):=by
 rcases le_total a b with h|h
 ·rw[Yl h,Yl (div_le_div_of_nonneg_right h hc)]
 ·rw[Yj h,Yj (div_le_div_of_nonneg_right h hc)]
private lemma X8 (a b:Nat) :(fInt4 a b:ℝ)/(4*(DD2:ℝ))=fInt ((a:ℝ)/(DD:ℝ)) ((b:ℝ)/(DD:ℝ)):=by
 have hD:(0:ℝ)<(DD:ℝ):=by norm_num[DD]
 have hD2:(DD2:ℝ)=(DD:ℝ)^2:=by norm_num[DD,DD2]
 rw[hD2];unfold fInt4
 by_cases h1:a≤ b
 ·rw[if_pos h1,Nat.cast_zero,zero_div]
  exact (W9 (div_nonneg (Nat.cast_nonneg _) hD.le)
   (div_le_div_of_nonneg_right (by exact_mod_cast h1) hD.le)).symm
 ·rw[if_neg h1]
  have hlt_b:(b:ℝ)/(DD:ℝ)<(a:ℝ)/(DD:ℝ) :=(div_lt_div_iff_of_pos_right hD).mpr (by exact_mod_cast (by omega:b< a))
  unfold fInt;rw[if_neg (not_lt.mpr hlt_b.le)]
  by_cases h2:2*b≤ a
  ·have h2R:2*((b:ℝ)/(DD:ℝ))≤(a:ℝ)/(DD:ℝ):=by
    rw[←mul_div_assoc];exact div_le_div_of_nonneg_right (by exact_mod_cast h2) hD.le
   rw[if_pos h2,if_pos h2R]
   have hsub:2*b*b≤ a*a:=by nlinarith
   rw[Nat.cast_sub hsub];push_cast;field_simp;ring
  ·have h2R:¬ 2*((b:ℝ)/(DD:ℝ))≤(a:ℝ)/(DD:ℝ):=by
    intro h;apply h2
    have:2*(b:ℝ)≤(a:ℝ):=(div_le_div_iff_of_pos_right hD).mp (by simpa [mul_div_assoc] using h)
    exact_mod_cast this
   rw[if_neg h2,if_neg h2R]
   have hle:b≤ a:=by omega
   rw[Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hle];push_cast;field_simp;ring
private lemma Kq (m0:Nat) :(pnc3_4 m0:ℝ)/(4*(DD2:ℝ))=pnc3Sum ((m0:ℝ)/(DD:ℝ)):=by
 unfold pnc3_4 pnc3Sum
 simp only[sum_Icc_succ_top (by decide:3≤4),sum_Icc_succ_top (by decide:3≤5),sum_Icc_succ_top (by decide:3≤6),sum_Icc_succ_top (by decide:3≤7),sum_Icc_succ_top (by decide:3≤8),sum_Icc_succ_top (by decide:3≤9),sum_Icc_succ_top (by decide:3≤10),sum_Icc_succ_top (by decide:3≤11),Icc_self,Finset.sum_singleton]
 push_cast;simp only[add_div,X8];norm_num[DD]
private lemma Vm {y y0 y1:ℝ} (hy0:y0≤ y) (hy1:y≤ y1) :y*(1-y)≤ max y0 (min y1 (1/2))*(1-max y0 (min y1 (1/2))):=by
 by_cases h1:y1≤1/2
 ·rw[Yl h1,Yi (hy0.trans hy1)];nlinarith
 ·push Not at h1
  rw[Yj h1.le]
  by_cases h2:1/2≤ y0
  ·rw[Yk h2];nlinarith
  ·push Not at h2
   rw[Yi h2.le];nlinarith[sq_nonneg (y-1/2)]
private lemma V8 {a a0 a1 b:ℝ} (ha0:a0≤ a) (ha1:a≤ a1) :a*b+(max 0 (1-a-b))^2/2 ≤ max (a0*b+(max 0 (1-a0-b))^2/2) (a1*b+(max 0 (1-a1-b))^2/2):=by
 rcases eq_or_lt_of_le (ha0.trans ha1) with heq|hlt
 ·have:a=a0:=le_antisymm (ha1.trans heq.symm.le) ha0
  rw[this];exact Ym _ _
 ·set t:ℝ:=(a-a0)/(a1-a0)
  have ht0:0≤ t:=div_nonneg (by linarith) (by linarith)
  have ht1:t≤1:=(div_le_one (by linarith)).mpr (by linarith)
  have ha_eq:a=(1-t)*a0+t*a1:=by dsimp only[t];field_simp[sub_ne_zero.mpr hlt.ne'];ring
  set u:=max 0 (1-a0-b);set v:=max 0 (1-a1-b)
  have hm_le:max 0 (1-a-b)≤(1-t)*u+t*v:=by
   refine max_le (by have hu:0≤ u:=Ym _ _;have hv:0≤ v:=Ym _ _;nlinarith) ?_
   have hu:1-a0-b≤ u:=Yn _ _;have hv:1-a1-b≤ v:=Yn _ _
   have:1-a-b=(1-t)*(1-a0-b)+t*(1-a1-b):=by rw[ha_eq];ring
   nlinarith
  have hsq:(max 0 (1-a-b))^2≤(1-t)*u^2+t*v^2:=by
   have h1:=pow_le_pow_left₀ (Ym _ _) hm_le 2
   have h2:((1-t)*u^2+t*v^2)-((1-t)*u+t*v)^2=t*(1-t)*(u-v)^2:=by ring
   have h3:0≤ t*(1-t)*(u-v)^2:=by positivity
   linarith
  have hconv:a*b+(max 0 (1-a-b))^2/2 ≤(1-t)*(a0*b+u^2/2)+t*(a1*b+v^2/2):=by
   have:a*b=(1-t)*(a0*b)+t*(a1*b):=by rw[ha_eq];ring
   linarith
  have hmax1:a0*b+u^2/2≤ max (a0*b+u^2/2) (a1*b+v^2/2):=Ym _ _;have hmax2:a1*b+v^2/2≤ max (a0*b+u^2/2) (a1*b+v^2/2):=Yn _ _;nlinarith
private lemma Kr {a a0 a1 b b0 b1:ℝ} (ha0:a0≤ a) (ha1:a≤ a1) (hb0:b0≤ b) (hb1:b≤ b1) :a*b+(max 0 (1-a-b))^2/2 ≤ max (max (a0*b0+(max 0 (1-a0-b0))^2/2) (a0*b1+(max 0 (1-a0-b1))^2/2))
     (max (a1*b0+(max 0 (1-a1-b0))^2/2) (a1*b1+(max 0 (1-a1-b1))^2/2)):=by
 have h1:=V8 ha0 ha1 (b:=b)
 have h2a:a0*b+(max 0 (1-a0-b))^2/2 ≤ max (a0*b0+(max 0 (1-a0-b0))^2/2) (a0*b1+(max 0 (1-a0-b1))^2/2):=by
  have h:=V8 hb0 hb1 (b:=a0);have e1:a0*b=b*a0:=mul_comm _ _
  have e2:1-a0-b=1-b-a0:=by ring
  have e3:a0*b0=b0*a0:=mul_comm _ _
  have e4:1-a0-b0=1-b0-a0:=by ring
  have e5:a0*b1=b1*a0:=mul_comm _ _
  have e6:1-a0-b1=1-b1-a0:=by ring
  rwa[e1,e2,e3,e4,e5,e6]
 have h2b:a1*b+(max 0 (1-a1-b))^2/2 ≤ max (a1*b0+(max 0 (1-a1-b0))^2/2) (a1*b1+(max 0 (1-a1-b1))^2/2):=by
  have h:=V8 hb0 hb1 (b:=a1);have e1:a1*b=b*a1:=mul_comm _ _
  have e2:1-a1-b=1-b-a1:=by ring
  have e3:a1*b0=b0*a1:=mul_comm _ _
  have e4:1-a1-b0=1-b0-a1:=by ring
  have e5:a1*b1=b1*a1:=mul_comm _ _
  have e6:1-a1-b1=1-b1-a1:=by ring
  rwa[e1,e2,e3,e4,e5,e6]
 exact h1.trans (max_le (h2a.trans (Ym _ _)) (h2b.trans (Yn _ _)))
private lemma Ve (a b:Nat) :(c4Term a b:ℝ)/(4*(DD2:ℝ)) =((a:ℝ)/(DD:ℝ))*((b:ℝ)/(DD:ℝ)) +(max 0 (1-(a:ℝ)/(DD:ℝ)-(b:ℝ)/(DD:ℝ)))^2/2:=by
 have hD:(0:ℝ)<(DD:ℝ):=by norm_num[DD]
 have hD2:(DD2:ℝ)=(DD:ℝ)^2:=by norm_num[DD,DD2]
 rw[hD2];unfold c4Term;dsimp only
 split_ifs with hle
 ·have hleR:(DD:ℝ)≤(a:ℝ)+(b:ℝ):=by exact_mod_cast hle
  have hneg:1-(a:ℝ)/(DD:ℝ)-(b:ℝ)/(DD:ℝ)≤0:=by
   have:((a:ℝ)+(b:ℝ))/(DD:ℝ)≥1:=(one_le_div hD).mpr hleR
   linarith[add_div (a:ℝ) (b:ℝ) (DD:ℝ)]
  rw[Yk hneg];push_cast;field_simp;ring
 ·have hlt:a+b≤ DD:=by omega
  have hpos:0≤1-(a:ℝ)/(DD:ℝ)-(b:ℝ)/(DD:ℝ):=by
   have:((a:ℝ)+(b:ℝ))/(DD:ℝ)≤1:=(div_le_one hD).mpr (by exact_mod_cast hlt)
   linarith[add_div (a:ℝ) (b:ℝ) (DD:ℝ)]
  rw[Yi hpos]
  have hsub:((DD-a-b:Nat):ℝ)=(DD:ℝ)-(a:ℝ)-(b:ℝ):=by
   rw[Nat.cast_sub (by omega:b≤ DD-a),Nat.cast_sub (by omega:a≤ DD)]
  push_cast;rw[hsub];field_simp;ring
private lemma Vz (x:Nat) (hx:x≤ DD) :((4*DD*x-2*x*x:Nat):ℝ)/(4*(DD2:ℝ)) =((x:ℝ)/(DD:ℝ))-((x:ℝ)/(DD:ℝ))^2/2:=by
 have hD:(0:ℝ)<(DD:ℝ):=by norm_num[DD]
 have hD2:(DD2:ℝ)=(DD:ℝ)^2:=by norm_num[DD,DD2]
 have hsub:2*x*x≤4*DD*x:=by nlinarith
 rw[hD2,Nat.cast_sub hsub];push_cast;field_simp;ring
private lemma Ks (x:Nat) (hx:x≤ DD) :((DD2+2*DD*x-x*x:Nat):ℝ)/(4*(DD2:ℝ)) =(1+2*((x:ℝ)/(DD:ℝ))-((x:ℝ)/(DD:ℝ))^2)/4:=by
 have hD:(0:ℝ)<(DD:ℝ):=by norm_num[DD]
 have hD2:(DD2:ℝ)=(DD:ℝ)^2:=by norm_num[DD,DD2]
 have hsub:x*x≤ DD2+2*DD*x:=by
  have:x*x≤ DD*DD:=Nat.mul_le_mul hx hx
  dsimp only[DD2,DD] at *;omega
 rw[Nat.cast_sub hsub,Nat.cast_add,hD2];push_cast;field_simp
private lemma Kj (m1_0 y0 m1_hi y_hi:Nat) (hy0D:y0≤ DD) (hm1_0D:m1_0≤ DD)
  (_hy_hiD:y_hi≤ DD) (hm1_hiD:m1_hi≤ DD)
  {m1 y:ℝ} (hm1_lo:(m1_0:ℝ)/(DD:ℝ)≤ m1) (hm1_up:m1≤(m1_hi:ℝ)/(DD:ℝ))
  (hy_lo:(y0:ℝ)/(DD:ℝ)≤ y) (hy_up:y≤(y_hi:ℝ)/(DD:ℝ))
  (hy_1y_bd:y*(1-y)≤((max y0 (min y_hi 13860)*(DD-max y0 (min y_hi 13860)):Nat):ℝ)/(DD2:ℝ)) :
  let c1r:ℝ:=if 2*m1≤1-y then 1/4-m1^2/2 else 0
  let c2r:ℝ:=if 1/2≤ m1 then (1-m1)^2/2 else 1/6
  let c3r:ℝ:=y*(1-y)+(max 0 (1-2*y-m1))^2/2
  let c4r:ℝ:=m1*y+(max 0 (1-y-m1))^2/2
  let ym:=max y0 (min y_hi 13860)
  let y1y:=ym*(DD-ym)
  let c1:=if 2*m1_0≤ DD-y0 then DD2-2*m1_0*m1_0 else 0
  let c2:=if DD≤2*m1_0 then 2*(DD-m1_0)*(DD-m1_0) else 512265600
  let r3:=if DD≤2*y0+m1_0 then 0 else DD-2*y0-m1_0
  let c3:=4*y1y+2*r3*r3
  let c4:=max (max (c4Term m1_0 y0) (c4Term m1_0 y_hi)) (max (c4Term m1_hi y0) (c4Term m1_hi y_hi))
  max (max c1r c2r) (max c3r c4r)≤((max (max c1 c2) (max c3 c4):Nat):ℝ)/(4*(DD2:ℝ)):=by
 intro c1r c2r c3r c4r ym y1y c1 c2 r3 c3 c4
 have hD:(0:ℝ)<(DD:ℝ):=by norm_num[DD]
 have hD2:(0:ℝ)<(DD2:ℝ):=by norm_num[DD2]
 have hD2eq:(DD2:ℝ)=(DD:ℝ)^2:=by norm_num[DD,DD2]
 have hm1_nn:0≤ m1:=le_trans (div_nonneg (Nat.cast_nonneg _) hD.le) hm1_lo
 have hc1:c1r≤(c1:ℝ)/(4*(DD2:ℝ)):=by
  dsimp only[c1r,c1]
  split_ifs with h1 h2 h2
  ·have hsub:2*m1_0*m1_0≤ DD2:=by
    have:2*m1_0≤ DD:=by omega
    have:2*m1_0*m1_0≤ DD*DD:=by nlinarith
    exact this
   rw[Nat.cast_sub hsub,hD2eq];push_cast;have hsq:((m1_0:ℝ)/(DD:ℝ))^2≤ m1^2:=pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hD.le) hm1_lo 2
   have heq:((DD:ℝ)^2-2*(m1_0:ℝ)*(m1_0:ℝ))/(4*(DD:ℝ)^2) =1/4-((m1_0:ℝ)/(DD:ℝ))^2/2:=by field_simp;ring
   linarith
  ·exfalso;apply h2
   have h1':2*((m1_0:ℝ)/(DD:ℝ))≤1-(y0:ℝ)/(DD:ℝ):=by linarith
   have h2':(2*m1_0:ℝ)≤((DD-y0:Nat):ℝ):=by
    rw[Nat.cast_sub hy0D]
    have:=Zo h1' hD.le
    have e1:2*((m1_0:ℝ)/(DD:ℝ))*(DD:ℝ)=2*(m1_0:ℝ):=by field_simp
    have e2:(1-(y0:ℝ)/(DD:ℝ))*(DD:ℝ)=(DD:ℝ)-(y0:ℝ):=by field_simp
    linarith
   exact_mod_cast h2'
  ·positivity
  ·norm_num
 have hc2:c2r≤(c2:ℝ)/(4*(DD2:ℝ)):=by
  dsimp only[c2r,c2]
  split_ifs with h1 h2 h2
  ·have hle1:m1≤1:=by
    have:=hm1_up.trans ((div_le_one hD).mpr (by exact_mod_cast hm1_hiD))
    exact this
   have hsq:(1-m1)^2≤(1-(m1_0:ℝ)/(DD:ℝ))^2 :=pow_le_pow_left₀ (by linarith) (by linarith) 2
   have heq:((2*(DD-m1_0)*(DD-m1_0):Nat):ℝ)/(4*(DD2:ℝ)) =(1-(m1_0:ℝ)/(DD:ℝ))^2/2:=by rw[hD2eq,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hm1_0D];push_cast;field_simp;ring
   linarith
  ·have h16:(512265600:ℝ)/(4*(DD2:ℝ))=1/6:=by norm_num[DD2]
   have hle1:m1≤1:=hm1_up.trans ((div_le_one hD).mpr (by exact_mod_cast hm1_hiD))
   push_cast;rw[h16];nlinarith
  ·exfalso;apply h1
   have:(1/2:ℝ)≤(m1_0:ℝ)/(DD:ℝ):=by
    have:(DD:ℝ)≤2*(m1_0:ℝ):=by exact_mod_cast h2
    rw[div_le_div_iff₀ (by norm_num) hD];linarith
   linarith
  ·have h16:(512265600:ℝ)/(4*(DD2:ℝ))=1/6:=by norm_num[DD2]
   push_cast;rw[h16]
 have hc3:c3r≤(c3:ℝ)/(4*(DD2:ℝ)):=by
  have hr3_bd:max 0 (1-2*y-m1)≤(r3:ℝ)/(DD:ℝ):=by
   dsimp only[r3]
   split_ifs with hle
   ·have hleR:(DD:ℝ)≤2*(y0:ℝ)+(m1_0:ℝ):=by exact_mod_cast hle
    have hneg:1-2*y-m1≤0:=by
     have:1≤2*((y0:ℝ)/(DD:ℝ))+(m1_0:ℝ)/(DD:ℝ):=by
      have:=(one_le_div hD).mpr hleR
      linarith[add_div (2*(y0:ℝ)) (m1_0:ℝ) (DD:ℝ),mul_div_assoc (2:ℝ) (y0:ℝ) (DD:ℝ)]
     linarith
    rw[Yk hneg];simp
   ·refine max_le (div_nonneg (Nat.cast_nonneg _) hD.le) ?_
    have hsub:((DD-2*y0-m1_0:Nat):ℝ)=(DD:ℝ)-2*(y0:ℝ)-(m1_0:ℝ):=by
     rw[Nat.cast_sub (by omega:m1_0≤ DD-2*y0),Nat.cast_sub (by omega:2*y0≤ DD)];push_cast;rfl
    rw[hsub,sub_div,sub_div,div_self hD.ne',mul_div_assoc];linarith
  have hsq:(max 0 (1-2*y-m1))^2≤((r3:ℝ)/(DD:ℝ))^2 :=pow_le_pow_left₀ (Ym _ _) hr3_bd 2
  have heq:(c3:ℝ)/(4*(DD2:ℝ))=(y1y:ℝ)/(DD2:ℝ)+((r3:ℝ)/(DD:ℝ))^2/2:=by dsimp only[c3];rw[hD2eq];push_cast;field_simp;ring
  dsimp only[c3r];linarith
 have hc4:c4r≤(c4:ℝ)/(4*(DD2:ℝ)):=by
  have h2d:=Kr hm1_lo hm1_up hy_lo hy_up;dsimp only[c4,c4r]
  rw[Nat.cast_max,Nat.cast_max,Nat.cast_max,Q7 (by positivity),Q7 (by positivity),Q7 (by positivity),Ve,Ve,Ve,Ve,show 1-y-m1=1-m1-y by ring]
  exact h2d
 rw[Nat.cast_max,Nat.cast_max,Nat.cast_max,Q7 (by positivity),Q7 (by positivity),Q7 (by positivity)]
 exact max_le (max_le (hc1.trans ((Ym _ _).trans (Ym _ _)))
            (hc2.trans ((Yn _ _).trans (Ym _ _))))
        (max_le (hc3.trans ((Ym _ _).trans (Yn _ _)))
            (hc4.trans ((Yn _ _).trans (Yn _ _))))
private lemma KeStrict (mod2:Bool) (m0 m1_0 y0 m_hi m1_hi y_hi tag:Nat)
  (hm_hiD:m_hi≤ DD) (hm1_hiD:m1_hi≤ DD) (hy_hiD:y_hi≤ DD)
  (hok:strictBoxCheck mod2 m0 m1_0 y0 m_hi m1_hi y_hi tag=true)
  {m m1 y:ℝ} (hm_lo:(m0:ℝ)/(DD:ℝ)≤ m) (hm_up:m≤(m_hi:ℝ)/(DD:ℝ))
  (hm1_lo:(m1_0:ℝ)/(DD:ℝ)≤ m1) (hm1_up:m1≤(m1_hi:ℝ)/(DD:ℝ))
  (hy_lo:(y0:ℝ)/(DD:ℝ)≤ y) (hy_up:y≤(y_hi:ℝ)/(DD:ℝ))
  (hmm1:m≤ m1) (hy0_nn:0≤ y) (hsum:m1+y≤1) :
  CaseBBoundAt (1/2-1/10000000) mod2 m m1 y:=by
 have hD:(0:ℝ)<(DD:ℝ):=by norm_num[DD]
 have hD2:(0:ℝ)<(DD2:ℝ):=by norm_num[DD2]
 have hD2eq:(DD2:ℝ)=(DD:ℝ)^2:=by norm_num[DD,DD2]
 have hm0_le_m1hi:m0≤ m1_hi:=by exact_mod_cast (div_le_div_iff_of_pos_right hD).mp (hm_lo.trans (hmm1.trans hm1_up))
 have hm10_y0:m1_0+y0≤ DD:=by
  have h1:((m1_0+y0:Nat):ℝ)/(DD:ℝ)≤1:=by rw[Nat.cast_add,add_div];linarith
  exact_mod_cast (div_le_one hD).mp h1
 unfold strictBoxCheck at hok
 have hc1:(m0>m1_hi || m1_0+y0>DD)=false:=by simp only[Bool.or_eq_false_iff,decide_eq_false_iff_not,not_lt];exact⟨hm0_le_m1hi,hm10_y0⟩
 rw[hc1] at hok;dsimp only at hok;set m_hi':=min m_hi m1_hi;set m1_0':=max m1_0 m0;set m1_hi':=min m1_hi (DD-y0);set y_hi':=min y_hi (DD-m1_0');have hm_hi'D:m_hi'≤ DD:=(Yp _ _).trans hm_hiD;have hm1_hi'D:m1_hi'≤ DD:=(Yp _ _).trans hm1_hiD;have hy_hi'D:y_hi'≤ DD:=(Yp _ _).trans hy_hiD
 have hm_up':m≤(m_hi':ℝ)/(DD:ℝ):=by dsimp only[m_hi'];rw[Nat.cast_min,Wl hD.le];exact le_min hm_up (hmm1.trans hm1_up)
 have hm1_lo':(m1_0':ℝ)/(DD:ℝ)≤ m1:=by dsimp only[m1_0'];rw[Nat.cast_max,Q7 hD.le];exact max_le hm1_lo (hm_lo.trans hmm1)
 have hm1_up':m1≤(m1_hi':ℝ)/(DD:ℝ):=by
  dsimp only[m1_hi'];rw[Nat.cast_min,Wl hD.le]
  refine le_min hm1_up ?_
  rw[Nat.cast_sub (by omega:y0≤ DD),sub_div,div_self hD.ne'];linarith
 have hy_up':y≤(y_hi':ℝ)/(DD:ℝ):=by
  dsimp only[y_hi'];rw[Nat.cast_min,Wl hD.le]
  refine le_min hy_up ?_
  have hm1_0'D:m1_0'≤ DD:=by dsimp only[m1_0'];omega
  rw[Nat.cast_sub hm1_0'D,sub_div,div_self hD.ne'];linarith
 have hm0_le:m0≤ m_hi':=by exact_mod_cast (div_le_div_iff_of_pos_right hD).mp (hm_lo.trans hm_up')
 have hm1_le:m1_0'≤ m1_hi':=by exact_mod_cast (div_le_div_iff_of_pos_right hD).mp (hm1_lo'.trans hm1_up')
 have hy_le:y0≤ y_hi':=by exact_mod_cast (div_le_div_iff_of_pos_right hD).mp (hy_lo.trans hy_up')
 have hc2:(m0>m_hi' || m1_0'>m1_hi' || y0>y_hi')=false:=by simp only[Bool.or_eq_false_iff,decide_eq_false_iff_not,not_lt];exact⟨⟨hm0_le,hm1_le⟩,hy_le⟩
 rw[hc2] at hok;simp only[Bool.false_eq_true,↓reduceIte] at hok
 set S_num:Nat:=if mod2 then 247 else 329
 set L2_hi:Nat:=if mod2 then 13860 else (max (DD-y0) y_hi'+1)/2
 set p1:=fInt4 (DD-y0) m1_0';set p2:=fInt4 L2_hi m0;set p3:=pnc3_4 m0;set pnc:=p1+p2+p3;set ym:=max y0 (min y_hi' 13860);set y1y:=ym*(DD-ym);set m1c:=min m1_hi' (DD-y0);set g4:=4*DD*m1c-2*m1c*m1c+fInt4 (DD-y0) m1c
 set S_pc:ℝ:=if mod2 then 1235/1000 else 1645/1000
 set L2:ℝ:=if mod2 then 1/2 else max (1-y) y/2
 have hS_eq:S_pc=(S_num:ℝ)/200:=by dsimp only[S_pc,S_num];cases mod2 <;> norm_num
 have hS_nn:0≤ S_pc:=by dsimp only[S_pc];cases mod2 <;> norm_num
 have hm_nn:0≤ m:=le_trans (div_nonneg (Nat.cast_nonneg _) hD.le) hm_lo;have hm1_nn:0≤ m1:=le_trans hm_nn hmm1
 have hm_le1:m≤1:=by linarith
 have hm1_le1:m1≤1:=by linarith
 have h1y_ub:1-y≤((DD-y0:Nat):ℝ)/(DD:ℝ):=by
  rw[Nat.cast_sub (by omega:y0≤ DD),sub_div,div_self hD.ne'];linarith
 have hL2_nn:0≤ L2:=by
  dsimp only[L2];cases mod2
  ·exact div_nonneg (le_trans hy0_nn (Yn _ _)) (by norm_num)
  ·norm_num
 have hL2_ub:L2≤(L2_hi:ℝ)/(DD:ℝ):=by
  dsimp only[L2,L2_hi];cases mod2
  ·simp only[Bool.false_eq_true,↓reduceIte]
   have hmax:max (1-y) y≤((max (DD-y0) y_hi':Nat):ℝ)/(DD:ℝ):=by rw[Nat.cast_max,Q7 hD.le];exact max_le (h1y_ub.trans (Ym _ _)) (hy_up'.trans (Yn _ _))
   have hceil:((max (DD-y0) y_hi':Nat):ℝ)≤2*(((max (DD-y0) y_hi'+1)/2:Nat):ℝ):=by
    exact_mod_cast (by omega:max (DD-y0) y_hi'≤2*((max (DD-y0) y_hi'+1)/2))
   have hdiv:=div_le_div_of_nonneg_right hceil hD.le;rw[mul_div_assoc] at hdiv;linarith only[hmax,hdiv]
  ·simp only[↓reduceIte];norm_num[DD]
 have hL2_hiD:L2_hi≤ DD:=by
  dsimp only[L2_hi];cases mod2
  ·simp only[Bool.false_eq_true,↓reduceIte];dsimp only[DD] at *;omega
  ·simp only[↓reduceIte];dsimp only[DD];omega
 have hp1_bd:fInt (1-y) m1≤(p1:ℝ)/(4*(DD2:ℝ)):=by
  rw[show (p1:ℝ)/(4*(DD2:ℝ))=fInt (((DD-y0:Nat):ℝ)/(DD:ℝ)) ((m1_0':ℝ)/(DD:ℝ)) from X8 _ _]
  exact (Wf (by linarith only[hm1_nn,hsum]) h1y_ub hm1_nn).trans
   (Wb (div_nonneg (Nat.cast_nonneg _) hD.le) hm1_lo' (div_nonneg (Nat.cast_nonneg _) hD.le))
 have hp2_bd:fInt L2 m≤(p2:ℝ)/(4*(DD2:ℝ)):=by
  rw[show (p2:ℝ)/(4*(DD2:ℝ))=fInt ((L2_hi:ℝ)/(DD:ℝ)) ((m0:ℝ)/(DD:ℝ)) from X8 _ _]
  exact (Wf hL2_nn hL2_ub hm_nn).trans
   (Wb (div_nonneg (Nat.cast_nonneg _) hD.le) hm_lo (div_nonneg (Nat.cast_nonneg _) hD.le))
 have hp3_bd:pnc3Sum m≤(p3:ℝ)/(4*(DD2:ℝ)):=by rw[show (p3:ℝ)/(4*(DD2:ℝ))=pnc3Sum ((m0:ℝ)/(DD:ℝ)) from Kq _];exact Ki (div_nonneg (Nat.cast_nonneg _) hD.le) hm_lo
 have hpnc_bd:fInt (1-y) m1+fInt L2 m+pnc3Sum m≤(pnc:ℝ)/(4*(DD2:ℝ)):=by dsimp only[pnc];push_cast;simp only[add_div];linarith only[hp1_bd,hp2_bd,hp3_bd]
 have hy1y_bd:y*(1-y)≤(y1y:ℝ)/(DD2:ℝ):=by
  have hmid:=Vm hy_lo hy_up'
  have hhalf:((13860:Nat):ℝ)/(DD:ℝ)=1/2:=by norm_num[DD]
  have hym_eq:max ((y0:ℝ)/(DD:ℝ)) (min ((y_hi':ℝ)/(DD:ℝ)) (1/2))=(ym:ℝ)/(DD:ℝ):=by change max ((y0:ℝ)/(DD:ℝ)) (min ((y_hi':ℝ)/(DD:ℝ)) (1/2)) =((max y0 (min y_hi' 13860):Nat):ℝ)/(DD:ℝ);simp only[←hhalf,Nat.cast_max,Nat.cast_min,Q7 hD.le,Wl hD.le]
  have hymD:ym≤ DD:=by dsimp only[ym];dsimp only[DD] at *;omega
  have hprod:((ym:ℝ)/(DD:ℝ))*(1-(ym:ℝ)/(DD:ℝ))=(y1y:ℝ)/(DD2:ℝ):=by dsimp only[y1y];rw[hD2eq,Nat.cast_mul,Nat.cast_sub hymD];field_simp
  rwa[hym_eq,hprod] at hmid
 have hm1c_eq:m1c=m1_hi':=Yl (Yq _ _)
 have hm1cD:m1c≤ DD:=by omega
 have hg4_bd:(m1-m1^2/2)+fInt (1-y) m1≤(g4:ℝ)/(4*(DD2:ℝ)):=by
  have h1:fInt (1-y) m1≤ fInt (((DD-y0:Nat):ℝ)/(DD:ℝ)) m1 :=Wf (by linarith only[hm1_nn,hsum]) h1y_ub hm1_nn
  have h2:(m1-m1^2/2)+fInt (((DD-y0:Nat):ℝ)/(DD:ℝ)) m1 ≤((m1c:ℝ)/(DD:ℝ)-((m1c:ℝ)/(DD:ℝ))^2/2) +fInt (((DD-y0:Nat):ℝ)/(DD:ℝ)) ((m1c:ℝ)/(DD:ℝ)) :=X0 (by rw[hm1c_eq];exact hm1_up')
    ((div_le_one hD).mpr (by exact_mod_cast hm1cD))
    ((div_le_one hD).mpr (by exact_mod_cast Nat.sub_le DD y0))
  have h3:(g4:ℝ)/(4*(DD2:ℝ)) =((m1c:ℝ)/(DD:ℝ)-((m1c:ℝ)/(DD:ℝ))^2/2) +fInt (((DD-y0:Nat):ℝ)/(DD:ℝ)) ((m1c:ℝ)/(DD:ℝ)):=by dsimp only[g4];rw[Nat.cast_add,add_div,Vz m1c hm1cD,X8]
  linarith only[h1,h2,h3]
 have hhit_m1c:m1-m1^2/2≤((4*DD*m1c-2*m1c*m1c:Nat):ℝ)/(4*(DD2:ℝ)):=by
  rw[Vz m1c hm1cD]
  have hle:m1≤(m1c:ℝ)/(DD:ℝ):=by rw[hm1c_eq];exact hm1_up'
  have hle1:(m1c:ℝ)/(DD:ℝ)≤1:=(div_le_one hD).mpr (by exact_mod_cast hm1cD)
  nlinarith only[hle,hle1]
 have hhit_mhi:m-m^2/2≤((4*DD*m_hi'-2*m_hi'*m_hi':Nat):ℝ)/(4*(DD2:ℝ)):=by
  rw[Vz m_hi' hm_hi'D]
  have hle1:(m_hi':ℝ)/(DD:ℝ)≤1:=(div_le_one hD).mpr (by exact_mod_cast hm_hi'D)
  nlinarith only[hm_up',hle1]
 have hamgm_mhi:(1+2*m-m^2)/4≤((DD2+2*DD*m_hi'-m_hi'*m_hi':Nat):ℝ)/(4*(DD2:ℝ)):=by
  rw[Ks m_hi' hm_hi'D]
  have hle1:(m_hi':ℝ)/(DD:ℝ)≤1:=(div_le_one hD).mpr (by exact_mod_cast hm_hi'D)
  nlinarith only[hm_up',hle1]
 match tag with
 | 1 =>
  simp only[Bool.and_eq_true] at hok;left
  refine⟨hok.1,?_⟩
  have hnat:(2:ℝ)*(pnc:ℝ)≤(DD2:ℝ)-8*(DD2:ℝ)/10000000:=by
   have h:=strictGate_real hok.2;push_cast at h;exact h
  have hdiv:(pnc:ℝ)/(4*(DD2:ℝ))≤(1/8-1/10000000):=by
   rw[div_le_iff₀ (by positivity)];linarith only[hnat]
  change 3/8+(fInt (1-y) m1+fInt L2 m+pnc3Sum m)≤(1/2-1/10000000);linarith only[hpnc_bd,hdiv]
 | 2 =>
  simp only[Bool.and_eq_true] at hok;right;left
  have h2a_nat:570000*((g4:ℝ)+(p2:ℝ)+(p3:ℝ))+1849*(S_num:ℝ)*(y_hi':ℝ)*(y_hi':ℝ) ≤1140000*(DD2:ℝ)-2280000*(DD2:ℝ)/10000000:=by
   have h:=strictGate_real hok.1;push_cast at h;exact h
  have h2b_nat:(20000-57*(S_num:ℝ))*(((4*DD*m1c-2*m1c*m1c:Nat):ℝ)) +20000*(pnc:ℝ)+400*(S_num:ℝ)*(y1y:ℝ)≤40000*(DD2:ℝ)-80000*(DD2:ℝ)/10000000:=by
   have hS_lt:57*S_num≤20000:=by dsimp only[S_num];cases mod2 <;> norm_num
   have h0:=strictGate_real hok.2
   rw[Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hS_lt] at h0;push_cast at h0;exact h0
  have hqa:(m1-m1^2/2)+((43/100*y)^2/(114/100))*S_pc +(fInt (1-y) m1+fInt L2 m+pnc3Sum m)≤(1/2-1/10000000):=by
   have hy_sq:y^2≤((y_hi':ℝ)/(DD:ℝ))^2:=pow_le_pow_left₀ hy0_nn hy_up' 2
   have hterm:((43/100*y)^2/(114/100))*S_pc ≤(1849*(S_num:ℝ)*(y_hi':ℝ)*(y_hi':ℝ))/(2280000*(DD2:ℝ)):=by
    rw[hS_eq,hD2eq];have hS_nn':(0:ℝ)≤(S_num:ℝ):=Nat.cast_nonneg _
    have heq:((43/100*((y_hi':ℝ)/(DD:ℝ)))^2/(114/100))*((S_num:ℝ)/200) =(1849*(S_num:ℝ)*(y_hi':ℝ)*(y_hi':ℝ))/(2280000*(DD:ℝ)^2):=by field_simp;ring
    have hle:((43/100*y)^2/(114/100))*((S_num:ℝ)/200) ≤((43/100*((y_hi':ℝ)/(DD:ℝ)))^2/(114/100))*((S_num:ℝ)/200):=by
     have:(43/100*y)^2≤(43/100*((y_hi':ℝ)/(DD:ℝ)))^2:=by
      rw[mul_pow,mul_pow];exact Zp hy_sq (by norm_num)
     exact Zo (div_le_div_of_nonneg_right this (by norm_num)) (by positivity)
    linarith only[hle,heq]
   have hsum_le:((g4:ℝ)+(p2:ℝ)+(p3:ℝ))/(4*(DD2:ℝ)) +(1849*(S_num:ℝ)*(y_hi':ℝ)*(y_hi':ℝ))/(2280000*(DD2:ℝ))≤(1/2-1/10000000):=by
    have hcomb:((g4:ℝ)+(p2:ℝ)+(p3:ℝ))/(4*(DD2:ℝ)) +(1849*(S_num:ℝ)*(y_hi':ℝ)*(y_hi':ℝ))/(2280000*(DD2:ℝ)) =(570000*((g4:ℝ)+(p2:ℝ)+(p3:ℝ))+1849*(S_num:ℝ)*(y_hi':ℝ)*(y_hi':ℝ)) /(2280000*(DD2:ℝ)):=by field_simp;ring
    rw[hcomb,div_le_iff₀ (by positivity)];linarith only[h2a_nat]
   have hsplit:((g4:ℝ)+(p2:ℝ)+(p3:ℝ))/(4*(DD2:ℝ)) =(g4:ℝ)/(4*(DD2:ℝ))+(p2:ℝ)/(4*(DD2:ℝ))+(p3:ℝ)/(4*(DD2:ℝ)):=by ring
   linarith only[hg4_bd,hp2_bd,hp3_bd,hterm,hsum_le,hsplit]
  have hqb:(m1-m1^2/2)+(y-y^2-(57/100)*m1+(57/200)*m1^2)*S_pc +(fInt (1-y) m1+fInt L2 m+pnc3Sum m)≤(1/2-1/10000000):=by
   have hrew:(m1-m1^2/2)+(y-y^2-(57/100)*m1+(57/200)*m1^2)*S_pc =(1-(57/100)*S_pc)*(m1-m1^2/2)+S_pc*(y*(1-y)):=by ring
   have hcoef_nn:0≤1-(57/100)*S_pc:=by dsimp only[S_pc];cases mod2 <;> norm_num
   have h1:=Zp hhit_m1c hcoef_nn;have h2:=Zp hy1y_bd hS_nn
   have hcomb:(1-(57/100)*S_pc)*(((4*DD*m1c-2*m1c*m1c:Nat):ℝ)/(4*(DD2:ℝ))) +S_pc*((y1y:ℝ)/(DD2:ℝ))+(pnc:ℝ)/(4*(DD2:ℝ)) =((20000-57*(S_num:ℝ))*(((4*DD*m1c-2*m1c*m1c:Nat):ℝ)) +20000*(pnc:ℝ)+400*(S_num:ℝ)*(y1y:ℝ))/(80000*(DD2:ℝ)):=by rw[hS_eq];field_simp;ring
   have hle_half:((20000-57*(S_num:ℝ))*(((4*DD*m1c-2*m1c*m1c:Nat):ℝ)) +20000*(pnc:ℝ)+400*(S_num:ℝ)*(y1y:ℝ))/(80000*(DD2:ℝ))≤(1/2-1/10000000):=by
    rw[div_le_iff₀ (by positivity)];linarith only[h2b_nat]
   linarith only[hrew,h1,h2,hpnc_bd,hcomb,hle_half]
  have hmax:max ((43/100*y)^2/(114/100)) (y-y^2-(57/100)*m1+(57/200)*m1^2)*S_pc ≤(1/2-1/10000000)-(m1-m1^2/2)-(fInt (1-y) m1+fInt L2 m+pnc3Sum m):=by
   rw[max_mul_of_nonneg _ _ hS_nn]
   exact max_le (by linarith only[hqa]) (by linarith only[hqb])
  change (m1-m1^2/2) +max ((43/100*y)^2/(114/100)) (y-y^2-(57/100)*m1+(57/200)*m1^2)*S_pc +(fInt (1-y) m1+fInt L2 m+pnc3Sum m)≤(1/2-1/10000000);linarith only[hmax]
 | 3 =>
  simp only[Bool.and_eq_true] at hok;right;right;left
  have h1:200*(g4:ℝ)≤271*(DD2:ℝ)-800*(DD2:ℝ)/10000000:=by
   have h:=strictGate_real hok.1;push_cast at h;exact h
  have h2:200*(4*(y1y:ℝ)+(p1:ℝ))≤271*(DD2:ℝ)-800*(DD2:ℝ)/10000000:=by
   have h:=strictGate_real hok.2;push_cast at h;exact h
  have hb1:(m1-m1^2/2)+fInt (1-y) m1≤(271/800-1/10000000):=by
   have:(g4:ℝ)/(4*(DD2:ℝ))≤(271/800-1/10000000):=by
    rw[div_le_iff₀ (by positivity)];linarith only[h1]
   linarith only[hg4_bd,this]
  have hb2:(y-y^2)+fInt (1-y) m1≤(271/800-1/10000000):=by
   have heq:(y1y:ℝ)/(DD2:ℝ)+(p1:ℝ)/(4*(DD2:ℝ)) =(4*(y1y:ℝ)+(p1:ℝ))/(4*(DD2:ℝ)):=by ring
   have hdiv:(4*(y1y:ℝ)+(p1:ℝ))/(4*(DD2:ℝ))≤(271/800-1/10000000):=by
    rw[div_le_iff₀ (by positivity)];linarith only[h2]
   have hy_eq:y-y^2=y*(1-y):=by ring
   linarith only[hy_eq,hy1y_bd,hp1_bd,heq,hdiv]
  have hmax:max (m1-m1^2/2) (y-y^2)≤(271/800-1/10000000)-fInt (1-y) m1 :=max_le (by linarith only[hb1]) (by linarith only[hb2])
  linarith only[hmax]
 | 4 =>
  right;right;right;left
  have hnat:200*(((4*DD*m_hi'-2*m_hi'*m_hi':Nat):ℝ)+(fInt4 L2_hi m_hi':ℝ) +(p1:ℝ)+(p3:ℝ))+4*(S_num:ℝ)*(y1y:ℝ)≤400*(DD2:ℝ)-800*(DD2:ℝ)/10000000:=by
   have h:=strictGate_real hok;push_cast at h ⊢;exact h
  have hmf:(m-m^2/2)+fInt L2 m ≤(((4*DD*m_hi'-2*m_hi'*m_hi':Nat):ℝ)+(fInt4 L2_hi m_hi':ℝ))/(4*(DD2:ℝ)):=by
   have h1:fInt L2 m≤ fInt ((L2_hi:ℝ)/(DD:ℝ)) m:=Wf hL2_nn hL2_ub hm_nn
   have h2:=X0 (L:=(L2_hi:ℝ)/(DD:ℝ)) hm_up'
    ((div_le_one hD).mpr (by exact_mod_cast hm_hi'D))
    ((div_le_one hD).mpr (by exact_mod_cast hL2_hiD))
   rw[add_div,Vz m_hi' hm_hi'D,X8];linarith only[h1,h2]
  have hSy:S_pc*y*(1-y)≤(S_num:ℝ)*(y1y:ℝ)/(200*(DD2:ℝ)):=by
   have h1:=Zp hy1y_bd hS_nn
   have heq:S_pc*(y*(1-y))=S_pc*y*(1-y):=by ring
   have heq2:S_pc*((y1y:ℝ)/(DD2:ℝ))=(S_num:ℝ)*(y1y:ℝ)/(200*(DD2:ℝ)):=by rw[hS_eq];ring
   linarith only[h1,heq,heq2]
  have hcomb:(((4*DD*m_hi'-2*m_hi'*m_hi':Nat):ℝ)+(fInt4 L2_hi m_hi':ℝ))/(4*(DD2:ℝ)) +(p1:ℝ)/(4*(DD2:ℝ))+(p3:ℝ)/(4*(DD2:ℝ))+(S_num:ℝ)*(y1y:ℝ)/(200*(DD2:ℝ)) =(200*(((4*DD*m_hi'-2*m_hi'*m_hi':Nat):ℝ)+(fInt4 L2_hi m_hi':ℝ) +(p1:ℝ)+(p3:ℝ))+4*(S_num:ℝ)*(y1y:ℝ))/(800*(DD2:ℝ)):=by field_simp;ring
  have hdiv:(200*(((4*DD*m_hi'-2*m_hi'*m_hi':Nat):ℝ)+(fInt4 L2_hi m_hi':ℝ) +(p1:ℝ)+(p3:ℝ))+4*(S_num:ℝ)*(y1y:ℝ))/(800*(DD2:ℝ))≤(1/2-1/10000000):=by
   rw[div_le_iff₀ (by positivity)];linarith only[hnat]
  change (m-m^2/2)+S_pc*y*(1-y)+(fInt (1-y) m1+fInt L2 m+pnc3Sum m)≤(1/2-1/10000000);linarith only[hmf,hp1_bd,hp3_bd,hSy,hcomb,hdiv]
 | 5 =>
  right;right;right;right;left
  have hS200:200≤ S_num:=by dsimp only[S_num];cases mod2 <;> norm_num
  have hnat:200*(((DD2+2*DD*m_hi'-m_hi'*m_hi':Nat):ℝ)+(pnc:ℝ)) +4*((S_num:ℝ)-200)*(y1y:ℝ)≤400*(DD2:ℝ)-800*(DD2:ℝ)/10000000:=by
   have h0:=strictGate_real hok
   rw[Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hS200] at h0;push_cast at h0;exact h0
  have hSy:(S_pc-1)*y*(1-y)≤((S_num:ℝ)-200)*(y1y:ℝ)/(200*(DD2:ℝ)):=by
   have hS1_nn:0≤ S_pc-1:=by dsimp only[S_pc];cases mod2 <;> norm_num
   have h1:=Zp hy1y_bd hS1_nn
   have heq:(S_pc-1)*(y*(1-y))=(S_pc-1)*y*(1-y):=by ring
   have heq2:(S_pc-1)*((y1y:ℝ)/(DD2:ℝ))=((S_num:ℝ)-200)*(y1y:ℝ)/(200*(DD2:ℝ)):=by rw[hS_eq];ring
   linarith only[h1,heq,heq2]
  have hcomb:((DD2+2*DD*m_hi'-m_hi'*m_hi':Nat):ℝ)/(4*(DD2:ℝ)) +(pnc:ℝ)/(4*(DD2:ℝ))+((S_num:ℝ)-200)*(y1y:ℝ)/(200*(DD2:ℝ)) =(200*(((DD2+2*DD*m_hi'-m_hi'*m_hi':Nat):ℝ)+(pnc:ℝ)) +4*((S_num:ℝ)-200)*(y1y:ℝ))/(800*(DD2:ℝ)):=by field_simp;ring
  have hdiv:(200*(((DD2+2*DD*m_hi'-m_hi'*m_hi':Nat):ℝ)+(pnc:ℝ)) +4*((S_num:ℝ)-200)*(y1y:ℝ))/(800*(DD2:ℝ))≤(1/2-1/10000000):=by
   rw[div_le_iff₀ (by positivity)];linarith only[hnat]
  change (1+2*m-m^2)/4+(S_pc-1)*y*(1-y)+(fInt (1-y) m1+fInt L2 m+pnc3Sum m)≤(1/2-1/10000000);linarith only[hamgm_mhi,hpnc_bd,hSy,hcomb,hdiv]
 | 6 =>
  right;right;right;right;right;left;set cm:=min (DD2+2*DD*m_hi'-m_hi'*m_hi') (4*DD*m_hi'-2*m_hi'*m_hi'+4*y1y)
  have hnat:200*((cm:ℝ)+(p1:ℝ))≤271*(DD2:ℝ)-800*(DD2:ℝ)/10000000:=by
   have h:=strictGate_real hok;push_cast at h ⊢;exact h
  have hmin_bd:min ((1+2*m-m^2)/4) ((m-m^2/2)+y*(1-y))≤(cm:ℝ)/(4*(DD2:ℝ)):=by
   dsimp only[cm]
   rw[Nat.cast_min,Wl (by positivity)]
   refine le_min ((Yp _ _).trans hamgm_mhi) ((Yq _ _).trans ?_)
   rw[Nat.cast_add,add_div]
   have heq:((4*y1y:Nat):ℝ)/(4*(DD2:ℝ))=(y1y:ℝ)/(DD2:ℝ):=by push_cast;ring
   linarith only[hhit_mhi,hy1y_bd,heq]
  have hdiv:((cm:ℝ)+(p1:ℝ))/(4*(DD2:ℝ))≤(271/800-1/10000000):=by
   rw[div_le_iff₀ (by positivity)];linarith only[hnat]
  have hsplit:((cm:ℝ)+(p1:ℝ))/(4*(DD2:ℝ))=(cm:ℝ)/(4*(DD2:ℝ))+(p1:ℝ)/(4*(DD2:ℝ)):=by ring
  linarith only[hmin_bd,hp1_bd,hdiv,hsplit]
 | 7 =>
  right;right;right;right;right;right
  have hhelly:=Kj m1_0' y0 m1_hi' y_hi' (by omega) (by dsimp only[m1_0'];omega) hy_hi'D hm1_hi'D
   hm1_lo' hm1_up' hy_lo hy_up' hy1y_bd
  dsimp only at hhelly
  set c1:=if 2*m1_0'≤ DD-y0 then DD2-2*m1_0'*m1_0' else 0
  set c2:=if DD≤2*m1_0' then 2*(DD-m1_0')*(DD-m1_0') else 512265600
  set r3:=if DD≤2*y0+m1_0' then 0 else DD-2*y0-m1_0'
  set c3:=4*y1y+2*r3*r3;set c4:=max (max (c4Term m1_0' y0) (c4Term m1_0' y_hi')) (max (c4Term m1_hi' y0) (c4Term m1_hi' y_hi'))
  have hnat:200*(((4*DD*m_hi'-2*m_hi'*m_hi':Nat):ℝ) +((max (max c1 c2) (max c3 c4):Nat):ℝ))≤271*(DD2:ℝ)-800*(DD2:ℝ)/10000000:=by
   have h:=strictGate_real hok;push_cast at h ⊢;exact h
  have hdiv:(((4*DD*m_hi'-2*m_hi'*m_hi':Nat):ℝ) +((max (max c1 c2) (max c3 c4):Nat):ℝ))/(4*(DD2:ℝ))≤(271/800-1/10000000):=by
   rw[div_le_iff₀ (by positivity)];linarith only[hnat]
  rw[add_div] at hdiv;linarith only[hhit_mhi,hhelly,hdiv]
 | 0=>simp at hok
 | _+8=>simp at hok
lemma VdStrict (mod2:Bool) (t:CTree) :∀ (m0 m1_0 y0 m_hi m1_hi y_hi:Nat),m_hi≤ DD->m1_hi≤ DD->y_hi≤ DD →
   midsLe t=true →
   strictCheckTree mod2 m0 m1_0 y0 m_hi m1_hi y_hi t=true →
   ∀ {m m1 y:ℝ},(m0:ℝ)/(DD:ℝ)≤ m->m≤(m_hi:ℝ)/(DD:ℝ) →
    (m1_0:ℝ)/(DD:ℝ)≤ m1->m1≤(m1_hi:ℝ)/(DD:ℝ) →
    (y0:ℝ)/(DD:ℝ)≤ y->y≤(y_hi:ℝ)/(DD:ℝ) →
    m≤ m1->0≤ y->m1+y≤1 →
    CaseBBoundAt (1/2-1/10000000) mod2 m m1 y:=by
 induction t with
 | L tag =>
  intro m0 m1_0 y0 m_hi m1_hi y_hi hm_hiD hm1_hiD hy_hiD _ hok m m1 y hm_lo hm_up hm1_lo hm1_up hy_lo hy_up hmm1 hy0 hsum
  exact KeStrict mod2 m0 m1_0 y0 m_hi m1_hi y_hi tag hm_hiD hm1_hiD hy_hiD hok
   hm_lo hm_up hm1_lo hm1_up hy_lo hy_up hmm1 hy0 hsum
 | N ax mid l r ihl ihr =>
  intro m0 m1_0 y0 m_hi m1_hi y_hi hm_hiD hm1_hiD hy_hiD hmids hok m m1 y hm_lo hm_up hm1_lo hm1_up hy_lo hy_up hmm1 hy0 hsum
  have hD:(0:ℝ)<(DD:ℝ):=by norm_num[DD]
  simp only[midsLe,Bool.and_eq_true,decide_eq_true_eq] at hmids;obtain⟨⟨hmidD,hml⟩,hmr⟩:=hmids;unfold strictCheckTree at hok;dsimp only at hok;set m_hi':=min m_hi m1_hi;set m1_0':=max m1_0 m0;set m1_hi':=min m1_hi (DD-y0);set y_hi':=min y_hi (DD-m1_0');have hm_hi'D:m_hi'≤ DD:=(Yp _ _).trans hm_hiD;have hm1_hi'D:m1_hi'≤ DD:=(Yp _ _).trans hm1_hiD;have hy_hi'D:y_hi'≤ DD:=(Yp _ _).trans hy_hiD
  have hm10_y0:m1_0+y0≤ DD:=by
   have h1:((m1_0+y0:Nat):ℝ)/(DD:ℝ)≤1:=by rw[Nat.cast_add,add_div];linarith
   exact_mod_cast (div_le_one hD).mp h1
  have hm0_D:m0≤ DD:=by
   have:(m0:ℝ)/(DD:ℝ)≤1:=by linarith
   exact_mod_cast (div_le_one hD).mp this
  have hm_up':m≤(m_hi':ℝ)/(DD:ℝ):=by dsimp only[m_hi'];rw[Nat.cast_min,Wl hD.le];exact le_min hm_up (hmm1.trans hm1_up)
  have hm1_lo':(m1_0':ℝ)/(DD:ℝ)≤ m1:=by dsimp only[m1_0'];rw[Nat.cast_max,Q7 hD.le];exact max_le hm1_lo (hm_lo.trans hmm1)
  have hm1_up':m1≤(m1_hi':ℝ)/(DD:ℝ):=by
   dsimp only[m1_hi'];rw[Nat.cast_min,Wl hD.le]
   refine le_min hm1_up ?_;rw[Nat.cast_sub (by omega:y0≤ DD),sub_div,div_self hD.ne'];linarith
  have hy_up':y≤(y_hi':ℝ)/(DD:ℝ):=by
   dsimp only[y_hi'];rw[Nat.cast_min,Wl hD.le]
   refine le_min hy_up ?_;rw[Nat.cast_sub (by dsimp only[m1_0'];omega:m1_0'≤ DD),sub_div,div_self hD.ne'];linarith
  split_ifs at hok with hax0 hax1
  ·simp only[Bool.and_eq_true] at hok
   rcases le_total m ((mid:ℝ)/(DD:ℝ)) with hle|hge
   ·exact ihl m0 m1_0' y0 mid m1_hi' y_hi' hmidD hm1_hi'D hy_hi'D hml hok.1 hm_lo hle hm1_lo' hm1_up' hy_lo hy_up' hmm1 hy0 hsum
   ·exact ihr mid m1_0' y0 m_hi' m1_hi' y_hi' hm_hi'D hm1_hi'D hy_hi'D hmr hok.2 hge hm_up' hm1_lo' hm1_up' hy_lo hy_up' hmm1 hy0 hsum
  ·simp only[Bool.and_eq_true] at hok
   rcases le_total m1 ((mid:ℝ)/(DD:ℝ)) with hle|hge
   ·exact ihl m0 m1_0' y0 m_hi' mid y_hi' hm_hi'D hmidD hy_hi'D hml hok.1 hm_lo hm_up' hm1_lo' hle hy_lo hy_up' hmm1 hy0 hsum
   ·exact ihr m0 mid y0 m_hi' m1_hi' y_hi' hm_hi'D hm1_hi'D hy_hi'D hmr hok.2 hm_lo hm_up' hge hm1_up' hy_lo hy_up' hmm1 hy0 hsum
  ·simp only[Bool.and_eq_true] at hok
   rcases le_total y ((mid:ℝ)/(DD:ℝ)) with hle|hge
   ·exact ihl m0 m1_0' y0 m_hi' m1_hi' mid hm_hi'D hm1_hi'D hmidD hml hok.1 hm_lo hm_up' hm1_lo' hm1_up' hy_lo hle hmm1 hy0 hsum
   ·exact ihr m0 m1_0' mid m_hi' m1_hi' y_hi' hm_hi'D hm1_hi'D hy_hi'D hmr hok.2 hm_lo hm_up' hm1_lo' hm1_up' hge hy_up' hmm1 hy0 hsum
end CaseBCertStrict

/-- The original finite rational box domain, with a verified positive
margin at every nonempty leaf. No added subdivision or target-case search. -/
theorem mixed_low_cert (mod2:Bool){m m1 y:ℝ}
    (hm:1/12≤m)(hm45:m≤45/100)(hmm1:m≤m1)(hy:0≤y)(hsum:m1+y≤1):
    CaseBBoundAt (1/2-1/10000000) mod2 m m1 y:=by
 have hm_lo:((2310:Nat):ℝ)/(CaseBCert.DD:ℝ)≤ m:=by
  have:((2310:Nat):ℝ)/(CaseBCert.DD:ℝ)=1/12:=by norm_num[CaseBCert.DD]
  linarith
 have hm_up:m≤((12474:Nat):ℝ)/(CaseBCert.DD:ℝ):=by
  have:((12474:Nat):ℝ)/(CaseBCert.DD:ℝ)=45/100:=by norm_num[CaseBCert.DD]
  linarith
 have hm1_lo:((2310:Nat):ℝ)/(CaseBCert.DD:ℝ)≤ m1:=hm_lo.trans hmm1
 have hm1_up:m1≤((27720:Nat):ℝ)/(CaseBCert.DD:ℝ):=by
  have:((27720:Nat):ℝ)/(CaseBCert.DD:ℝ)=1:=by norm_num[CaseBCert.DD]
  linarith
 have hy_lo:((0:Nat):ℝ)/(CaseBCert.DD:ℝ)≤ y:=by simpa using hy
 have hy_up:y≤((27720:Nat):ℝ)/(CaseBCert.DD:ℝ):=by
  have:((27720:Nat):ℝ)/(CaseBCert.DD:ℝ)=1:=by norm_num[CaseBCert.DD]
  linarith
 cases mod2
 ·exact CaseBCertStrict.VdStrict false CaseBCert.treeF 2310 2310 0 12474 27720 27720
   (by decide) (by decide) (by decide) CaseBCert.midsF CaseBCertStrict.strict_okF
   hm_lo hm_up hm1_lo hm1_up hy_lo hy_up hmm1 hy hsum
 ·exact CaseBCertStrict.VdStrict true CaseBCert.treeT 2310 2310 0 12474 27720 27720
   (by decide) (by decide) (by decide) CaseBCert.midsT CaseBCertStrict.strict_okT
   hm_lo hm_up hm1_lo hm1_up hy_lo hy_up hmm1 hy hsum

#print axioms CaseBCertStrict.strict_okF
#print axioms CaseBCertStrict.strict_okT
#print axioms mixed_low_cert
end Erdos272Licensed
