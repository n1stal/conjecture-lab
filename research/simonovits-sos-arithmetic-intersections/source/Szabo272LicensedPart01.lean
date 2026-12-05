/- Source-only modular derivative of the Apache-2.0 licensed Left to Solve
proof of Szabó's original arithmetic-intersection asymptotic theorem.
Original solver @gdyan2022, repo lefttosolve2/open-math-agents,
proofs/Erdos272.erdos_272.variants.szabo.lean, raw source SHA256
8035b4e8e8c9713c6f793037018b3e39b9783483cb53ff2be21c933cfc2b49a6.
Modifications: split at full declaration boundaries, expose formerly
file-private helpers across modules, remove terminal OMA task macro.
All reused mathematical bodies remain those of the credited author.
Preserve the repository Apache LICENSE and exact immutable upstream commit.
This new module layout is source-only, not a compiled receipt. -/
module
public import FormalConjectures.ErdosProblems.«272»
/- The original proof uses the factorization, central binomial and primorial
   bounds, not Bertrand's real-analysis inequality. Import the exact modules
   declaring those bounds to avoid an unrelated convex-analysis dependency. -/
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.NumberTheory.Primorial

@[expose] public section
namespace Szabo272
open Finset Filter Asymptotics
open Real (log)
abbrev Zt:=Erdos272.IsArithInterSet
abbrev Zf:=Finset
theorem Za {α:Type*} {s:Finset α} {p:α->Prop} [DecidablePred p] {a:α}:a∈s.filter p↔a∈s/\p a:=Finset.mem_filter
theorem Zb {α:Type*} [Preorder α] [LocallyFiniteOrder α] {a b x:α}:x∈Finset.Icc a b↔a≤ x/\x≤ b:=Finset.mem_Icc
theorem Zc {α:Type*} {a:α} {s:Finset α}:a∈(s:Set α)↔a∈s:=Finset.mem_coe
theorem Zd {α:Type*} [DecidableEq α] {a:α} {s t:Finset α}:a∈s∪t↔a∈s\/a∈t:=Finset.mem_union
theorem Ze {α:Type*} [DecidableEq α] {a:α} {s:Finset α} (t:Finset α):a∈s->a∈s∪t:=Finset.mem_union_left t
theorem Zg {α:Type*} [DecidableEq α] {a:α} (s:Finset α) {t:Finset α}:a∈t->a∈s∪t:=Finset.mem_union_right s
theorem Zh {α β:Type*} {s:Finset α} {t:Finset β} {p:α × β}:p∈s ×ˢ t↔p.1∈s/\p.2∈t:=Finset.mem_product
theorem Zi {α β:Type*} [DecidableEq β] {f:α->β} {s:Finset α} {b:β}:b∈s.image f↔∃ a∈s,f a=b:=Finset.mem_image
theorem Zj {α:Type*} {a b:α}:a∈({b}:Finset α)↔a=b:=Finset.mem_singleton
theorem Zk {α:Type*} {s t:Finset α}:Disjoint s t↔∀ ⦃a⦄,a∈s->a∉t:=Finset.disjoint_left
theorem Zl {α:Type*} (p:α->Prop) [DecidablePred p] (s:Finset α):s.filter p⊆s:=Finset.filter_subset p s
theorem Zm {α:Type*} {s t:Finset α} (h:s⊆t):s.card≤ t.card:=Finset.card_le_card h
theorem Zn {α:Type*} [DecidableEq α] {a:α} {s t:Finset α}:a∈s∩t↔a∈s/\a∈t:=Finset.mem_inter
theorem Zo {a b c:ℝ} (h:a≤ b) (hc:0≤ c):a*c≤ b*c:=mul_le_mul_of_nonneg_right h hc
theorem Zp {a b c:ℝ} (h:b≤ c) (ha:0≤ a):a*b≤ a*c:=mul_le_mul_of_nonneg_left h ha
theorem Zq {α:Type*} [DecidableEq α] {s t:Finset α} (h:Disjoint s t):(s∪t).card=s.card+t.card:=Finset.card_union_of_disjoint h
theorem Zr {α:Type*} [DecidableEq α] {s₁ s₂:Finset α}:s₁⊆s₁∪s₂:=Finset.subset_union_left
theorem Zs {α:Type*} [DecidableEq α] {s₁ s₂:Finset α}:s₂⊆s₁∪s₂:=Finset.subset_union_right
theorem Zu {α:Type*} [DecidableEq α] {s₁ s₂ s₃:Finset α}:s₁⊆s₃->s₂⊆s₃->s₁∪s₂⊆s₃:=Finset.union_subset
theorem Zw {α:Type*} [DecidableEq α] {a b:α} {s:Finset α}:a∈s.erase b↔a≠b/\a∈s:=Finset.mem_erase
theorem Zx {α:Type*} [DecidableEq α] {a b:α} {s:Finset α}:a∈insert b s↔a=b\/a∈s:=Finset.mem_insert
theorem Zy {α:Type*} {s t:Finset α}:s∈t.powerset↔s⊆t:=Finset.mem_powerset
theorem Zz {α:Type*} {s t:Finset α} {n:ℕ}:s∈t.powersetCard n↔s⊆t/\s.card=n:=Finset.mem_powersetCard
theorem Yb {α:Type*} [DecidableEq α] {s t:Finset α} (h:s⊆t):(t \ s).card+s.card=t.card:=Finset.card_sdiff_add_card_eq_card h
theorem Yc {a b:ℕ} (k:ℕ) (h:a≤ b):a*k≤ b*k:=Nat.mul_le_mul_right k h
theorem Yd (k:ℕ) {a b:ℕ} (h:a≤ b):k*a≤ k*b:=Nat.mul_le_mul_left k h
theorem Ye {α:Type*} [DecidableEq α] {a:α} {s t:Finset α}:a∈s \ t↔a∈s/\a∉t:=Finset.mem_sdiff
theorem Yf {α:Type*} [DecidableEq α] {s₁ s₂:Finset α}:s₁∩s₂⊆s₁:=Finset.inter_subset_left
theorem Yg {α:Type*} [DecidableEq α] {s₁ s₂:Finset α}:s₁∩s₂⊆s₂:=Finset.inter_subset_right
theorem Yh {α:Type*} [DecidableEq α] (s t:Finset α):(s∪t).card≤ s.card+t.card:=Finset.card_union_le s t
theorem Yi {α:Type*} [LinearOrder α] {a b:α} (h:a≤ b):max a b=b:=max_eq_right h
theorem Yj {α:Type*} [LinearOrder α] {a b:α} (h:b≤ a):min a b=b:=min_eq_right h
theorem Yk {α:Type*} [LinearOrder α] {a b:α} (h:b≤ a):max a b=a:=max_eq_left h
theorem Yl {α:Type*} [LinearOrder α] {a b:α} (h:a≤ b):min a b=a:=min_eq_left h
theorem Ym {α:Type*} [LinearOrder α] (a b:α):a≤ max a b:=le_max_left a b
theorem Yn {α:Type*} [LinearOrder α] (a b:α):b≤ max a b:=le_max_right a b
theorem Yp {α:Type*} [LinearOrder α] (a b:α):min a b≤ a:=min_le_left a b
theorem Yq {α:Type*} [LinearOrder α] (a b:α):min a b≤ b:=min_le_right a b
def IsAP (X:Zf ℕ):Prop :=∃ a d k:ℕ,0< k/\(1< k->0< d)/\∀ x,x∈X↔∃ i< k,x=a+i*d
lemma Qn (X:Zf ℕ) (l:ℕ∞) (hl:0< l)
  (h:(SetLike.coe X).IsAPOfLength l):IsAP X:=by
 obtain⟨a,d,-,hX⟩:=h
 rcases Nat.eq_zero_or_pos d with rfl|hd
 ·refine⟨a,0,1,by omega,by omega,fun x=>?_⟩
  have hx:x∈X↔x∈(SetLike.coe X:Set ℕ):=Iff.rfl;rw[hx,hX]
  constructor
  ·rintro⟨n,-,rfl⟩
   exact⟨0,by omega,by simp⟩
  ·rintro⟨i,hi,rfl⟩
   have h0:((0:ℕ):ℕ∞)< l:=by exact_mod_cast hl
   exact⟨0,h0,by simp⟩
 ·have hfin:l≠⊤:=by
   intro htop;subst htop
   have hinj:Function.Injective (fun n:ℕ=>a+n*d):=fun m n hmn =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hmn)
   have hsub:Set.range (fun n:ℕ=>a+n*d)⊆(X:Set ℕ):=by
    rintro _ ⟨n,rfl⟩
    rw[hX]
    exact⟨n,WithTop.coe_lt_top n,by simp[smul_eq_mul]⟩
   exact Set.infinite_range_of_injective hinj (X.finite_toSet.subset hsub)
  obtain⟨k,rfl⟩:∃ k:ℕ,l=(k:ℕ∞):=⟨l.toNat,(ENat.natCast_toNat hfin).symm⟩
  have hk:0< k:=by exact_mod_cast hl
  refine⟨a,d,k,hk,fun _=>hd,fun x=>?_⟩
  have hx:x∈X↔x∈(SetLike.coe X:Set ℕ):=Iff.rfl;rw[hx,hX]
  constructor
  ·rintro⟨n,hn,rfl⟩
   exact⟨n,by exact_mod_cast hn,by simp[smul_eq_mul]⟩
  ·rintro⟨i,hi,rfl⟩
   exact⟨i,by exact_mod_cast hi,by simp[smul_eq_mul]⟩
lemma Qo {X:Zf ℕ} {a d k:ℕ} (hk:0< k) (hd:1< k->0< d)
  (hX:∀ x,x∈X↔∃ i< k,x=a+i*d):X.card=k:=by
 have heq:X=(range k).image (fun i=>a+i*d):=by
  ext x;simp only[Zi,mem_range,hX]
  exact⟨fun ⟨i,hi,hx⟩=>⟨i,hi,hx.symm⟩,fun ⟨i,hi,hx⟩=>⟨i,hi,hx.symm⟩⟩
 rw[heq]
 rcases Nat.eq_or_lt_of_le hk with rfl|hk1
 ·simp
 ·have hd':0< d:=hd hk1
  rw[card_image_of_injective _ (fun i j hij =>
   Nat.eq_of_mul_eq_mul_right hd' (by omega)),card_range]
lemma W4 {X:Zf ℕ} (hne:X.Nonempty) (h2:X.card≤2):IsAP X:=by
 have h1:1≤ X.card:=card_pos.mpr hne
 rcases Nat.eq_or_lt_of_le h1 with hcard1|hcard2
 ·obtain⟨a,rfl⟩:=card_eq_one.mp hcard1.symm
  refine⟨a,0,1,by omega,by omega,fun x=>?_⟩
  simp
 ·have hc2:X.card=2:=by omega
  obtain⟨a,b,hab,rfl⟩:=card_eq_two.mp hc2
  rcases lt_or_gt_of_ne hab with hlt|hgt
  ·refine⟨a,b-a,2,by omega,fun _=>by omega,fun x=>?_⟩
   simp only[Zx,Zj]
   constructor
   ·rintro (rfl|rfl)
    ·exact⟨0,by omega,by simp⟩
    ·exact⟨1,by omega,by omega⟩
   ·rintro⟨i,hi,rfl⟩
    interval_cases i
    ·simp
    ·simp;omega
  ·refine⟨b,a-b,2,by omega,fun _=>by omega,fun x=>?_⟩
   simp only[Zx,Zj]
   constructor
   ·rintro (rfl|rfl)
    ·exact⟨1,by omega,by omega⟩
    ·exact⟨0,by omega,by simp⟩
   ·rintro⟨i,hi,rfl⟩
    interval_cases i
    ·simp
    ·simp;omega
lemma Wk {X:Zf ℕ} (hne:X.Nonempty) (hnot:¬ IsAP X) :3≤ X.card:=by
 by_contra h
 exact hnot (W4 hne (by omega))
lemma Wa {X:Zf ℕ} {a d k:ℕ} (hk:0< k) (_hd:1< k->0< d)
  (hX:∀ x,x∈X↔∃ i< k,x=a+i*d) :
  a∈X/\a+(k-1)*d∈X/\∀ x∈X,a≤ x/\x≤ a+(k-1)*d:=by
 refine⟨(hX a).mpr ⟨0,hk,by simp⟩,(hX _).mpr ⟨k-1,by omega,rfl⟩,?_⟩
 intro x hx;obtain⟨i,hi,rfl⟩:=(hX x).mp hx
 exact⟨Nat.le_add_right _ _,Nat.add_le_add_left (Yc d (by omega)) a⟩
def Qf (S:Zf ℕ) (z d:ℕ):Zf ℕ :=S.filter (fun x=>x % d=z % d ∧
  ∀ y∈Icc (min z x) (max z x),y % d=z % d->y∈S)
lemma Qu (S:Zf ℕ) (z d x:ℕ) :x∈Qf S z d↔x∈S/\x % d=z % d ∧
   ∀ y,min z x≤ y->y≤ max z x->y % d=z % d->y∈S:=by
 unfold Qf;rw[Za]
 constructor
 ·rintro⟨h1,h2,h3⟩
  exact⟨h1,h2,fun y hy1 hy2 hy3=>h3 y (Zb.mpr ⟨hy1,hy2⟩) hy3⟩
 ·rintro⟨h1,h2,h3⟩
  exact⟨h1,h2,fun y hy hy3=>h3 y (Zb.mp hy).1 (Zb.mp hy).2 hy3⟩
lemma Qz (S:Zf ℕ) (z d:ℕ):Qf S z d⊆S :=Zl _ _
lemma Q4 {S:Zf ℕ} {z:ℕ} (hz:z∈S) (d:ℕ):z∈Qf S z d:=by
 rw[Qu]
 refine⟨hz,rfl,fun y hy1 hy2 _=>?_⟩
 have hyz:y=z:=by omega
 rwa[hyz]
lemma Wh {S:Zf ℕ} {z d:ℕ} (hd:0< d) (hz:z∈S) :IsAP (Qf S z d):=by
 have hne:(Qf S z d).Nonempty:=⟨z,Q4 hz d⟩;set a:=(Qf S z d).min' hne;set b:=(Qf S z d).max' hne;have ha:a∈Qf S z d:=min'_mem _ hne;have hb:b∈Qf S z d:=max'_mem _ hne;have hab:a≤ b:=min'_le _ b hb;have hamod:a % d=z % d:=((Qu S z d a).mp ha).2.1;have hbmod:b % d=z % d:=((Qu S z d b).mp hb).2.1;have hdvd:d ∣ b-a:=(Nat.modEq_iff_dvd' hab).mp (hamod.trans hbmod.symm);obtain⟨m,hm⟩:=hdvd
 have hba:b=a+m*d:=by rw[Nat.mul_comm];omega
 refine⟨a,d,m+1,by omega,fun _=>hd,fun x=>?_⟩
 constructor
 ·intro hx
  have hx1:a≤ x:=min'_le _ x hx;have hx2:x≤ b:=le_max' _ x hx;have hxmod:x % d=a % d:=(((Qu S z d x).mp hx).2.1).trans hamod.symm;obtain⟨i,hi⟩:=(Nat.modEq_iff_dvd' hx1).mp hxmod.symm
  have hxi:x=a+i*d:=by rw[Nat.mul_comm];omega
  have hi_le:i≤ m:=Nat.le_of_mul_le_mul_right (by omega:i*d≤ m*d) hd
  exact⟨i,by omega,hxi⟩
 ·rintro⟨i,hi,rfl⟩
  have hle:a+i*d≤ b:=by rw[hba];exact Nat.add_le_add_left (Yc d (by omega)) a
  have hmod:(a+i*d) % d=z % d:=by rw[Nat.add_mul_mod_self_right,hamod]
  have haS:=(Qu S z d a).mp ha;have hbS:=(Qu S z d b).mp hb;have hza:a≤ z:=min'_le _ z (Q4 hz d);have hzb:z≤ b:=le_max' _ z (Q4 hz d)
  have hmemS:∀ y,a≤ y->y≤ b->y % d=z % d->y∈S:=by
   intro y hy1 hy2 hym
   rcases le_total y z with hyz|hzy
   ·exact haS.2.2 y (by omega) (by omega) hym
   ·exact hbS.2.2 y (by omega) (by omega) hym
  rw[Qu]
  refine⟨hmemS (a+i*d) (Nat.le_add_right _ _) hle hmod,hmod,fun y hy1 hy2 hym=>?_⟩
  exact hmemS y (by omega) (by omega) hym
lemma Qv {S A:Zf ℕ} {a d k z:ℕ} (hAS:A⊆S) (hd:0< d)
  (hA:∀ x,x∈A↔∃ i< k,x=a+i*d) (hz:z∈A):A⊆Qf S z d:=by
 intro x hx;obtain⟨iz,hiz,hzeq⟩:=(hA z).mp hz;obtain⟨ix,hix,hxeq⟩:=(hA x).mp hx;rw[Qu]
 refine⟨hAS hx,?_,?_⟩
 ·rw[hxeq,hzeq,Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right]
 ·intro y hy1 hy2 hymod
  have hay:a≤ y:=by omega
  have hmoda:a % d=y % d:=by rw[hymod,hzeq,Nat.add_mul_mod_self_right]
  obtain⟨iy,hiy⟩:=(Nat.modEq_iff_dvd' hay).mp hmoda
  have hyeq:y=a+iy*d:=by rw[Nat.mul_comm];omega
  have hiy_lt:iy< k:=by
   have hmax:iy*d≤ max iz ix*d:=by
    rcases le_total iz ix with hle|hle
    ·have:z≤ x:=by rw[hzeq,hxeq];exact Nat.add_le_add_left (Yc d hle) a
     have:max iz ix=ix:=Yi hle
     rw[this];omega
    ·have:x≤ z:=by rw[hzeq,hxeq];exact Nat.add_le_add_left (Yc d hle) a
     have:max iz ix=iz:=Yk hle
     rw[this];omega
   have hle':iy≤ max iz ix:=Nat.le_of_mul_le_mul_right hmax hd;exact lt_of_le_of_lt hle' (max_lt hiz hix)
  exact hAS ((hA y).mpr ⟨iy,hiy_lt,hyeq⟩)

end Szabo272
