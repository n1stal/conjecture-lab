/- Modified Apache-2.0 LTS proof credited to @gdyan2022,
lefttosolve2/open-math-agents proofs/Erdos272.erdos_272.variants.szabo.lean,
SHA256 8035b4e8e8c9713c6f793037018b3e39b9783483cb53ff2be21c933cfc2b49a6.
New observation: the positive quadratic surplus in the actual coprime
pair accounting pays an additional tenth of the entire centered AP family.
This proves strict AP depletion in the near-maximal, no-AP-avoider branch
without importing any of the unlicensed stronger prior.
Preserve original LICENSE/immutable commit if distributed.
-/
module
public import LicensedMixedActual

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
lemma VkSurplus (N c d:ℕ) (hN:1≤ N) (hc:c∈Icc 1 N)
  (hd:d∈Icc 1 N) (Pd:Zf (Zf ℕ))
  (getU getV:Zf ℕ->ℕ)
  (hUV:∀ A∈Pd,getU A*d< c/\c+getV A*d≤ N ∧
   (∀ x,x∈A↔(∃ i≤ getU A,x=c-i*d)\/(∃ j≤ getV A,x=c+j*d))) :
  let Pd1:=Pd.filter (fun A=>1≤ getU A/\1≤ getV A/\Nat.Coprime (getU A) (getV A))
  let E_LR:=Pd1.image (fun A=>({c-getU A*d,c+getV A*d}:Zf ℕ))
  let uMax:=(Pd.image getU).max.unbotD 0
  let vMax:=(Pd.image getV).max.unbotD 0
  let E_L:=(((Icc 1 uMax) ×ˢ (Icc 1 uMax)).filter (fun z=>z.1< z.2/\Nat.Coprime z.1 z.2)).image
   (fun z=>({c-z.1*d,c-z.2*d}:Zf ℕ))
  let E_R:=(((Icc 1 vMax) ×ˢ (Icc 1 vMax)).filter (fun z=>z.1< z.2/\Nat.Coprime z.1 z.2)).image
   (fun z=>({c+z.1*d,c+z.2*d}:Zf ℕ))
  (11/10:ℝ)*(Pd.card:ℝ)≤(E_LR.card:ℝ)+(E_L.card:ℝ)+(E_R.card:ℝ) +120*((N:ℝ)/(d:ℝ))*(log (N:ℝ)+2):=by
 intro Pd1 E_LR uMax vMax E_L E_R;have hd1:=(Zb.mp hd).1;have hdN:=(Zb.mp hd).2
 rcases Pd.eq_empty_or_nonempty with hPd0|hPdne
 ·rw[hPd0,card_empty,Nat.cast_zero,mul_zero]
  have hlog_nn:0≤ log (N:ℝ):=Real.log_nonneg (by exact_mod_cast hN)
  positivity
 have huMax_ex:1≤ uMax->∃ A∈Pd,getU A=uMax:=by
  intro hu;obtain⟨A,hA,hAmax⟩:=exists_max_image Pd getU hPdne
  have hmax:(Pd.image getU).max=(getU A:WithBot ℕ):=by
   refine le_antisymm ?_ (Finset.le_max (mem_image_of_mem getU hA))
   rw[Finset.max_le_iff];intro x hx;obtain⟨B,hB,rfl⟩:=Zi.mp hx;exact WithBot.coe_le_coe.mpr (hAmax B hB)
  exact⟨A,hA,by simp only[uMax,hmax];rfl⟩
 have hvMax_ex:1≤ vMax->∃ A∈Pd,getV A=vMax:=by
  intro hv;obtain⟨A,hA,hAmax⟩:=exists_max_image Pd getV hPdne
  have hmax:(Pd.image getV).max=(getV A:WithBot ℕ):=by
   refine le_antisymm ?_ (Finset.le_max (mem_image_of_mem getV hA))
   rw[Finset.max_le_iff];intro x hx;obtain⟨B,hB,rfl⟩:=Zi.mp hx;exact WithBot.coe_le_coe.mpr (hAmax B hB)
  exact⟨A,hA,by simp only[vMax,hmax];rfl⟩
 have huMax_le:∀ A∈Pd,getU A≤ uMax:=by
  intro A hA;obtain⟨B,hB,hBmax⟩:=exists_max_image Pd getU hPdne
  have hmax:(Pd.image getU).max=(getU B:WithBot ℕ):=by
   refine le_antisymm ?_ (Finset.le_max (mem_image_of_mem getU hB))
   rw[Finset.max_le_iff];intro x hx;obtain⟨C,hC,rfl⟩:=Zi.mp hx;exact WithBot.coe_le_coe.mpr (hBmax C hC)
  have:uMax=getU B:=by simp only[uMax,hmax];rfl
  rw[this];exact hBmax A hA
 have hvMax_le:∀ A∈Pd,getV A≤ vMax:=by
  intro A hA;obtain⟨B,hB,hBmax⟩:=exists_max_image Pd getV hPdne
  have hmax:(Pd.image getV).max=(getV B:WithBot ℕ):=by
   refine le_antisymm ?_ (Finset.le_max (mem_image_of_mem getV hB))
   rw[Finset.max_le_iff];intro x hx;obtain⟨C,hC,rfl⟩:=Zi.mp hx;exact WithBot.coe_le_coe.mpr (hBmax C hC)
  have:vMax=getV B:=by simp only[vMax,hmax];rfl
  rw[this];exact hBmax A hA
 set Nd:=N/d;have hNd1:1≤ Nd:=Nat.div_pos hdN hd1
 have hu_le_Nd:uMax≤ Nd:=by
  rcases Nat.eq_zero_or_pos uMax with h0|hpos
  ·omega
  ·obtain⟨A,hAPd,hAu⟩:=huMax_ex hpos
   have huc:=(hUV A hAPd).1;rw[hAu] at huc;have hcN:=(Zb.mp hc).2
   exact (Nat.le_div_iff_mul_le hd1).mpr (by omega)
 have hv_le_Nd:vMax≤ Nd:=by
  rcases Nat.eq_zero_or_pos vMax with h0|hpos
  ·omega
  ·obtain⟨A,hAPd,hAv⟩:=hvMax_ex hpos
   have hvN:=(hUV A hAPd).2.1;rw[hAv] at hvN
   exact (Nat.le_div_iff_mul_le hd1).mpr (by omega)
 have hinj_UV:Set.InjOn (fun A=>(getU A,getV A)) (Pd:Set (Zf ℕ)):=by intro A hA B hB heq;have eu:getU A=getU B:=congrArg Prod.fst heq;have ev:getV A=getV B:=congrArg Prod.snd heq;ext x;rw[(hUV A (Zc.mp hA)).2.2 x,(hUV B (Zc.mp hB)).2.2 x,eu,ev]
 have hELR_eq:E_LR.card=Pd1.card:=by
  refine card_image_of_injOn fun A hA B hB heq=>?_
  obtain⟨hAPd,huA,hvA,-⟩:=Za.mp (Zc.mp hA);obtain⟨hBPd,huB,hvB,-⟩:=Za.mp (Zc.mp hB);have hucA:=(hUV A hAPd).1;have hucB:=(hUV B hBPd).1
  have h1:c-getU A*d< c:=by have:=Nat.mul_pos huA hd1;omega
  have h2:c< c+getV A*d:=by have:=Nat.mul_pos hvA hd1;omega
  have h3:c-getU B*d< c:=by have:=Nat.mul_pos huB hd1;omega
  have h4:c< c+getV B*d:=by have:=Nat.mul_pos hvB hd1;omega
  have hm1:c-getU A*d∈({c-getU B*d,c+getV B*d}:Zf ℕ):=by rw[←heq];simp
  have hm2:c+getV A*d∈({c-getU B*d,c+getV B*d}:Zf ℕ):=by rw[←heq];simp
  simp only[Zx,Zj] at hm1 hm2
  have eu:getU A=getU B:=Nat.eq_of_mul_eq_mul_right hd1 (by omega)
  have ev:getV A=getV B:=Nat.eq_of_mul_eq_mul_right hd1 (by omega)
  exact hinj_UV (Zc.mpr hAPd) (Zc.mpr hBPd) (Prod.ext eu ev)
 set Pd0:=Pd.filter (fun A=>getU A=0\/getV A=0)
 set Pd2:=Pd.filter (fun A=>1≤ getU A/\1≤ getV A/\¬ Nat.Coprime (getU A) (getV A))
 have hPd_sub:Pd⊆Pd1∪Pd0∪Pd2:=by
  intro A hA
  by_cases h0:getU A=0\/getV A=0
  ·exact Ze _ (Zg _ (Za.mpr ⟨hA,h0⟩))
  ·by_cases hcop:Nat.Coprime (getU A) (getV A)
   ·exact Ze _ (Ze _ (Za.mpr ⟨hA,by omega,by omega,hcop⟩))
   ·exact Zg _ (Za.mpr ⟨hA,by omega,by omega,hcop⟩)
 have hPd0_le:Pd0.card≤2*(Nd+1):=by
  have hmaps:Set.MapsTo (fun A=>(getU A,getV A)) (Pd0:Set (Zf ℕ))
    ((({0} ×ˢ Icc 0 Nd)∪(Icc 0 Nd ×ˢ {0}):Zf (ℕ × ℕ)):Set (ℕ × ℕ)):=by
   intro A hA;obtain⟨hAPd,h0⟩:=Za.mp (Zc.mp hA);have hu:=(huMax_le A hAPd).trans hu_le_Nd;have hv:=(hvMax_le A hAPd).trans hv_le_Nd;rw[Zc,Zd]
   rcases h0 with hu0|hv0
   ·left;exact Zh.mpr ⟨Zj.mpr hu0,Zb.mpr ⟨Nat.zero_le _,hv⟩⟩
   ·right;exact Zh.mpr ⟨Zb.mpr ⟨Nat.zero_le _,hu⟩,Zj.mpr hv0⟩
  have hinj0:Set.InjOn (fun A=>(getU A,getV A)) (Pd0:Set (Zf ℕ)) :=hinj_UV.mono (Finset.coe_subset.mpr (Zl _ _))
  calc Pd0.card≤(({0} ×ˢ Icc 0 Nd)∪(Icc 0 Nd ×ˢ {0})).card :=
        card_le_card_of_injOn _ hmaps hinj0
    _≤({0} ×ˢ Icc 0 Nd).card+(Icc 0 Nd ×ˢ {0}).card:=Yh _ _
    _=2*(Nd+1):=by simp[Nat.card_Icc];ring
 have hPd2_le:(Pd2.card:ℝ)≤(43/100:ℝ)*(uMax:ℝ)*(vMax:ℝ) +50*(Nd:ℝ)*(log (Nd:ℝ)+2):=by
  rcases Nat.eq_zero_or_pos uMax with hu0|hupos
  ·have hPd2_0:Pd2=∅:=by
    rw[eq_empty_iff_forall_notMem];intro A hA;obtain⟨hAPd,hu1,-⟩:=Za.mp hA
    have:=huMax_le A hAPd;omega
   rw[hPd2_0,card_empty,Nat.cast_zero]
   have:=Real.log_nonneg (show (1:ℝ)≤(Nd:ℝ) by exact_mod_cast hNd1);positivity
  rcases Nat.eq_zero_or_pos vMax with hv0|hvpos
  ·have hPd2_0:Pd2=∅:=by
    rw[eq_empty_iff_forall_notMem];intro A hA;obtain⟨hAPd,-,hv1,-⟩:=Za.mp hA
    have:=hvMax_le A hAPd;omega
   rw[hPd2_0,card_empty,Nat.cast_zero]
   have:=Real.log_nonneg (show (1:ℝ)≤(Nd:ℝ) by exact_mod_cast hNd1);positivity
  let Box:=((Icc 1 uMax) ×ˢ (Icc 1 vMax)).filter (fun z=>¬ Nat.Coprime z.1 z.2)
  have hmaps2:Set.MapsTo (fun A=>(getU A,getV A)) (Pd2:Set (Zf ℕ)) (Box:Set (ℕ × ℕ)):=by
   intro A hA;obtain⟨hAPd,hu1,hv1,hnc⟩:=Za.mp (Zc.mp hA)
   exact Zc.mpr (Za.mpr ⟨Zh.mpr
    ⟨Zb.mpr ⟨hu1,huMax_le A hAPd⟩,Zb.mpr ⟨hv1,hvMax_le A hAPd⟩⟩,hnc⟩)
  have hinj2:Set.InjOn (fun A=>(getU A,getV A)) (Pd2:Set (Zf ℕ)) :=hinj_UV.mono (Finset.coe_subset.mpr (Zl _ _))
  have hle:(Pd2.card:ℝ)≤(Box.card:ℝ):=by exact_mod_cast card_le_card_of_injOn _ hmaps2 hinj2
  have hbox:=Wt Nd 0 uMax 0 vMax hNd1 (by omega) (by omega)
  have heqB:Box=((Icc (0+1) (0+uMax)) ×ˢ (Icc (0+1) (0+vMax))).filter
    (fun z=>1< Nat.gcd z.1 z.2):=by
   ext ⟨x,y⟩;simp only[Box,Za,Zh,Zb,Nat.zero_add,Nat.Coprime]
   constructor
   ·rintro⟨⟨⟨hx1,hxu⟩,⟨hy1,hyv⟩⟩,hne⟩
    have hg:0< Nat.gcd x y:=Nat.gcd_pos_of_pos_left y (by omega)
    exact⟨⟨⟨hx1,hxu⟩,⟨hy1,hyv⟩⟩,by omega⟩
   ·rintro⟨hxy,hgt⟩
    exact⟨hxy,by omega⟩
  rw[heqB] at hle;exact hle.trans hbox
 have hEL_ge:(285/1000:ℝ)*(uMax:ℝ)^2-26*(Nd:ℝ)*(log (Nd:ℝ)+2)≤(E_L.card:ℝ):=by
  rcases Nat.eq_zero_or_pos uMax with hu0|hupos
  ·rw[hu0];norm_num
   have hlog_nn:0≤ log (Nd:ℝ):=Real.log_nonneg (by exact_mod_cast hNd1)
   have h1:(0:ℝ)≤26*(Nd:ℝ)*(log (Nd:ℝ)+2):=by positivity
   have h2:(0:ℝ)≤(E_L.card:ℝ):=Nat.cast_nonneg _;linarith
  have hinjL:Set.InjOn (fun z:ℕ × ℕ=>({c-z.1*d,c-z.2*d}:Zf ℕ))
    ((((Icc 1 uMax) ×ˢ (Icc 1 uMax)).filter (fun z=>z.1< z.2/\Nat.Coprime z.1 z.2)):Set (ℕ × ℕ)):=by
   intro ⟨i₁,j₁⟩ h1 ⟨i₂,j₂⟩ h2 heq;dsimp only at heq;obtain⟨hP1,hlt1,-⟩:=Za.mp (Zc.mp h1);obtain⟨hP2,hlt2,-⟩:=Za.mp (Zc.mp h2);dsimp only at hlt1 hlt2;obtain⟨A,hAPd,hAu⟩:=huMax_ex hupos;have huc:=(hUV A hAPd).1;rw[hAu] at huc;have hj1:j₁*d< c:=lt_of_le_of_lt (Yc d (Zb.mp (Zh.mp hP1).2).2) huc;have hj2:j₂*d< c:=lt_of_le_of_lt (Yc d (Zb.mp (Zh.mp hP2).2).2) huc;have hi1:i₁*d< j₁*d:=Nat.mul_lt_mul_of_pos_right hlt1 hd1;have hi2:i₂*d< j₂*d:=Nat.mul_lt_mul_of_pos_right hlt2 hd1
   have hm1:c-i₁*d∈({c-i₂*d,c-j₂*d}:Zf ℕ):=by rw[←heq];simp
   have hm2:c-j₁*d∈({c-i₂*d,c-j₂*d}:Zf ℕ):=by rw[←heq];simp
   simp only[Zx,Zj] at hm1 hm2
   ext <;> dsimp
   ·exact Nat.eq_of_mul_eq_mul_right hd1 (by omega)
   ·exact Nat.eq_of_mul_eq_mul_right hd1 (by omega)
  have heqL:E_L.card=(((Icc (0+1) (0+uMax)) ×ˢ (Icc (0+1) (0+uMax))).filter
    (fun z=>z.1< z.2/\Nat.gcd z.1 z.2=1)).card:=by
   rw[card_image_of_injOn hinjL];congr 1;ext ⟨x,y⟩;simp only[Za,Zh,Zb,Nat.zero_add,Nat.Coprime]
  rw[heqL];exact W5 Nd 0 uMax hNd1 (by omega)
 have hER_ge:(285/1000:ℝ)*(vMax:ℝ)^2-26*(Nd:ℝ)*(log (Nd:ℝ)+2)≤(E_R.card:ℝ):=by
  rcases Nat.eq_zero_or_pos vMax with hv0|hvpos
  ·rw[hv0];norm_num
   have hlog_nn:0≤ log (Nd:ℝ):=Real.log_nonneg (by exact_mod_cast hNd1)
   have h1:(0:ℝ)≤26*(Nd:ℝ)*(log (Nd:ℝ)+2):=by positivity
   have h2:(0:ℝ)≤(E_R.card:ℝ):=Nat.cast_nonneg _;linarith
  have hinjR:Set.InjOn (fun z:ℕ × ℕ=>({c+z.1*d,c+z.2*d}:Zf ℕ))
    ((((Icc 1 vMax) ×ˢ (Icc 1 vMax)).filter (fun z=>z.1< z.2/\Nat.Coprime z.1 z.2)):Set (ℕ × ℕ)):=by
   intro ⟨i₁,j₁⟩ h1 ⟨i₂,j₂⟩ h2 heq;dsimp only at heq;obtain⟨-,hlt1,-⟩:=Za.mp (Zc.mp h1);obtain⟨-,hlt2,-⟩:=Za.mp (Zc.mp h2);dsimp only at hlt1 hlt2;have hi1:i₁*d< j₁*d:=Nat.mul_lt_mul_of_pos_right hlt1 hd1;have hi2:i₂*d< j₂*d:=Nat.mul_lt_mul_of_pos_right hlt2 hd1
   have hm1:c+i₁*d∈({c+i₂*d,c+j₂*d}:Zf ℕ):=by rw[←heq];simp
   have hm2:c+j₁*d∈({c+i₂*d,c+j₂*d}:Zf ℕ):=by rw[←heq];simp
   simp only[Zx,Zj] at hm1 hm2
   ext <;> dsimp
   ·exact Nat.eq_of_mul_eq_mul_right hd1 (by omega)
   ·exact Nat.eq_of_mul_eq_mul_right hd1 (by omega)
  have heqR:E_R.card=(((Icc (0+1) (0+vMax)) ×ˢ (Icc (0+1) (0+vMax))).filter
    (fun z=>z.1< z.2/\Nat.gcd z.1 z.2=1)).card:=by
   rw[card_image_of_injOn hinjR];congr 1;ext ⟨x,y⟩;simp only[Za,Zh,Zb,Nat.zero_add,Nat.Coprime]
  rw[heqR];exact W5 Nd 0 vMax hNd1 (by omega)
 have hPd_le:Pd.card≤ Pd1.card+Pd0.card+Pd2.card:=by have h1:=(Zm hPd_sub).trans (Yh _ _);have h2:=Yh Pd1 Pd0;omega
 have hPd_R:(Pd.card:ℝ)≤(E_LR.card:ℝ)+(Pd0.card:ℝ)+(Pd2.card:ℝ):=by rw[hELR_eq];exact_mod_cast hPd_le
 have hPd0_R:(Pd0.card:ℝ)≤2*((Nd:ℝ)+1):=by exact_mod_cast hPd0_le
 have hNd_le:(Nd:ℝ)≤(N:ℝ)/(d:ℝ):=Nat.cast_div_le
 have hlog_Nd:log (Nd:ℝ)≤ log (N:ℝ) :=Real.log_le_log (by exact_mod_cast hNd1) (by exact_mod_cast Nat.div_le_self N d)
 have hlog_nn:0≤ log (N:ℝ):=Real.log_nonneg (by exact_mod_cast hN)
 have hNd1R:(1:ℝ)≤(Nd:ℝ):=by exact_mod_cast hNd1
 have hPd_box:Pd.card≤(uMax+1)*(vMax+1):=by
  have hmaps:Set.MapsTo (fun A=>(getU A,getV A)) (Pd:Set (Zf ℕ))
      ((Finset.product (Icc 0 uMax) (Icc 0 vMax)):Finset (ℕ×ℕ)):=by
    intro A hA
    apply Finset.mem_coe.mpr
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _,huMax_le A (Zc.mp hA)⟩,
      Finset.mem_Icc.mpr ⟨Nat.zero_le _,hvMax_le A (Zc.mp hA)⟩⟩
  have hcard:=card_le_card_of_injOn _ hmaps hinj_UV
  change Pd.card ≤ ((Icc 0 uMax) ×ˢ (Icc 0 vMax)).card at hcard
  rw [Finset.card_product,Nat.card_Icc,Nat.card_Icc,Nat.sub_zero,Nat.sub_zero] at hcard
  exact hcard
 have hPd_boxR:(Pd.card:ℝ)≤((uMax:ℝ)+1)*((vMax:ℝ)+1):=by exact_mod_cast hPd_box
 have huR:(uMax:ℝ)≤(Nd:ℝ):=by exact_mod_cast hu_le_Nd
 have hvR:(vMax:ℝ)≤(Nd:ℝ):=by exact_mod_cast hv_le_Nd
 have hPdQuad:(Pd.card:ℝ)≤((uMax:ℝ)^2+(vMax:ℝ)^2)/2+2*(Nd:ℝ)+1:=by
  nlinarith only [hPd_boxR,huR,hvR,sq_nonneg ((uMax:ℝ)-(vMax:ℝ))]
 have hamgm:(43/100:ℝ)*(uMax:ℝ)*(vMax:ℝ)≤
      (215/1000:ℝ)*((uMax:ℝ)^2+(vMax:ℝ)^2):=by
  nlinarith only [sq_nonneg ((uMax:ℝ)-(vMax:ℝ))]
 have hlogNd0:0≤log (Nd:ℝ):=Real.log_nonneg hNd1R
 have hsmallerr:2*((Nd:ℝ)+1)+(1/10:ℝ)*(2*(Nd:ℝ)+1)≤
       10*(Nd:ℝ)*(log (Nd:ℝ)+2):=by
  nlinarith only [hNd1R,mul_nonneg (show 0≤(Nd:ℝ) by positivity) hlogNd0]
 have hbetter:(11/10:ℝ)*(Pd.card:ℝ)≤
      (E_LR.card:ℝ)+(E_L.card:ℝ)+(E_R.card:ℝ)+
      112*(Nd:ℝ)*(log (Nd:ℝ)+2):=by
  nlinarith only [hPd_R,hPd0_R,hPd2_le,hEL_ge,hER_ge,hPdQuad,hamgm,hsmallerr,
    sq_nonneg (uMax:ℝ),sq_nonneg (vMax:ℝ)]
 have herr:112*(Nd:ℝ)*(log (Nd:ℝ)+2)≤120*((N:ℝ)/(d:ℝ))*(log (N:ℝ)+2):=by
  have h1:(Nd:ℝ)*(log (Nd:ℝ)+2)≤(Nd:ℝ)*(log (N:ℝ)+2):=
    mul_le_mul_of_nonneg_left (by linarith only [hlog_Nd]) (by positivity)
  have h2:(Nd:ℝ)*(log (N:ℝ)+2)≤((N:ℝ)/(d:ℝ))*(log (N:ℝ)+2):=
    mul_le_mul_of_nonneg_right hNd_le (by linarith only [hlog_nn])
  have h3:0≤((N:ℝ)/(d:ℝ))*(log (N:ℝ)+2):=by
    exact mul_nonneg (by positivity) (by linarith only [hlog_nn])
  linarith only [h1,h2,h3]
 linarith only [hbetter,herr]
lemma WxSurplus (N c:ℕ) (hN:1≤ N) (hc:c∈Icc 1 N)
  (P_c:Zf (Zf ℕ))
  (hPc_sub:∀ A∈P_c,A⊆Icc 1 N)
  (hPc:∀ A∈P_c,IsAP A/\2≤ A.card/\c∈A) :
  ∃ E_P:Zf (Zf ℕ),E_P⊆((Icc 1 N).erase c).powersetCard 2 ∧
   (∀ e∈E_P,∃ A∈P_c,e⊆A) ∧
   (∀ e∈E_P,∀ x y,e={x,y}->x≠y →
    ∃ A∈P_c,∃ a d k,2≤ k/\1≤ d/\(∀ z,z∈A↔∃ i< k,z=a+i*d) ∧
     Nat.gcd (max c x-min c x) (max c y-min c y)=d) ∧
   (11/10:ℝ)*(P_c.card:ℝ)≤(E_P.card:ℝ)+200*(N:ℝ)*(log (N:ℝ)+2)^2:=by
 classical
 have hstep_ex:∀ A∈P_c,∃ d:ℕ,1≤ d/\d≤ N ∧
   ∃ x₀ k,2≤ k/\(∀ x,x∈A↔∃ i< k,x=x₀+i*d):=by
  intro A hA;obtain⟨⟨a,d,k,hk,hdk,hX⟩,h2,-⟩:=hPc A hA
  have hk2:2≤ k:=by rwa[Qo hk hdk hX] at h2
  have hd1:1≤ d:=hdk (by omega)
  have hsubA:A⊆Icc 1 N:=hPc_sub A hA;have hmm:=Wa hk hdk hX;have ha1:=(Zb.mp (hsubA hmm.1)).1;have hbN:=(Zb.mp (hsubA hmm.2.1)).2
  have hdN:d≤ N:=by
   have:d≤(k-1)*d:=Nat.le_mul_of_pos_left d (by omega);omega
  exact⟨d,hd1,hdN,a,k,hk2,hX⟩
 let step:Zf ℕ->ℕ:=fun A=>if hA:A∈P_c then (hstep_ex A hA).choose else 0
 have hstep:∀ A∈P_c,1≤ step A/\step A≤ N ∧
   ∃ x₀ k,2≤ k/\∀ x,x∈A↔∃ i< k,x=x₀+i*step A:=by
  intro A hA;simpa only [step,dif_pos hA] using (hstep_ex A hA).choose_spec
 have hspan_ex:∀ A∈P_c,∃ u v:ℕ,u*step A< c/\c+v*step A≤ N ∧
   (∀ x,x∈A↔(∃ i≤ u,x=c-i*step A)\/(∃ j≤ v,x=c+j*step A)):=by
  intro A hA;obtain⟨hd1,-,x₀,k,hk2,hX⟩:=hstep A hA;set d:=step A;have hsubA:A⊆Icc 1 N:=hPc_sub A hA;obtain⟨ic,hic,hic_eq⟩:=(hX c).mp (hPc A hA).2.2
  have hmin_ge1:1≤ x₀:=(Zb.mp (hsubA ((hX x₀).mpr ⟨0,by omega,by simp⟩))).1
  have hmax_leN:x₀+(k-1)*d≤ N:=(Zb.mp (hsubA ((hX _).mpr ⟨k-1,by omega,rfl⟩))).2
  refine⟨ic,k-1-ic,by omega,?_,fun x=>?_⟩
  ·have:ic*d+(k-1-ic)*d=(k-1)*d:=by rw[←Nat.add_mul];congr 1;omega
   omega
  ·rw[hX x];constructor
   ·rintro⟨i,hi,rfl⟩
    rcases le_total i ic with hle|hge
    ·left;refine⟨ic-i,by omega,?_⟩
     have:(ic-i)*d+i*d=ic*d:=by rw[←Nat.add_mul];congr 1;omega
     omega
    ·right;refine⟨i-ic,by omega,?_⟩
     have:ic*d+(i-ic)*d=i*d:=by rw[←Nat.add_mul];congr 1;omega
     omega
   ·rintro (⟨i,hi,rfl⟩|⟨j,hj,rfl⟩)
    ·refine⟨ic-i,by omega,?_⟩
     have:(ic-i)*d+i*d=ic*d:=by rw[←Nat.add_mul];congr 1;omega
     omega
    ·refine⟨ic+j,by omega,?_⟩
     rw[hic_eq,Nat.add_mul];omega
 let getU:Zf ℕ->ℕ:=fun A=>if hA:A∈P_c then (hspan_ex A hA).choose else 0
 let getV:Zf ℕ->ℕ:=fun A=>if hA:A∈P_c then (hspan_ex A hA).choose_spec.choose else 0
 have hgetUV:∀ A∈P_c,getU A*step A< c/\c+getV A*step A≤ N ∧
   (∀ x,x∈A↔(∃ i≤ getU A,x=c-i*step A)\/(∃ j≤ getV A,x=c+j*step A)):=by
  intro A hA;simpa only [getU,getV,dif_pos hA] using (hspan_ex A hA).choose_spec.choose_spec
 let Pd:ℕ->Zf (Zf ℕ):=fun d=>P_c.filter (fun A=>step A=d)
 let Pd1:ℕ->Zf (Zf ℕ):=fun d=>(Pd d).filter (fun A=>1≤ getU A/\1≤ getV A/\Nat.Coprime (getU A) (getV A))
 let E_LR:ℕ->Zf (Zf ℕ):=fun d=>(Pd1 d).image (fun A=>({c-getU A*d,c+getV A*d}:Zf ℕ))
 let uMax:ℕ->ℕ:=fun d=>((Pd d).image getU).max.unbotD 0
 let vMax:ℕ->ℕ:=fun d=>((Pd d).image getV).max.unbotD 0
 let E_L:ℕ->Zf (Zf ℕ):=fun d =>
  (((Icc 1 (uMax d)) ×ˢ (Icc 1 (uMax d))).filter (fun z=>z.1< z.2/\Nat.Coprime z.1 z.2)).image
   (fun z=>({c-z.1*d,c-z.2*d}:Zf ℕ))
 let E_R:ℕ->Zf (Zf ℕ):=fun d =>
  (((Icc 1 (vMax d)) ×ˢ (Icc 1 (vMax d))).filter (fun z=>z.1< z.2/\Nat.Coprime z.1 z.2)).image
   (fun z=>({c+z.1*d,c+z.2*d}:Zf ℕ))
 have huMax_ex:∀ d,1≤ uMax d->∃ A∈Pd d,getU A=uMax d:=by
  intro d hu
  rcases (Pd d).eq_empty_or_nonempty with hemp|hne
  ·exfalso;simp[uMax,hemp] at hu
  ·obtain⟨A,hA,hAmax⟩:=exists_max_image (Pd d) getU hne
   have hmax:((Pd d).image getU).max=(getU A:WithBot ℕ):=by
    refine le_antisymm ?_ (Finset.le_max (mem_image_of_mem getU hA))
    rw[Finset.max_le_iff];intro x hx;obtain⟨B,hB,rfl⟩:=Zi.mp hx;exact WithBot.coe_le_coe.mpr (hAmax B hB)
   exact⟨A,hA,by simp only[uMax,hmax];rfl⟩
 have hvMax_ex:∀ d,1≤ vMax d->∃ A∈Pd d,getV A=vMax d:=by
  intro d hv
  rcases (Pd d).eq_empty_or_nonempty with hemp|hne
  ·exfalso;simp[vMax,hemp] at hv
  ·obtain⟨A,hA,hAmax⟩:=exists_max_image (Pd d) getV hne
   have hmax:((Pd d).image getV).max=(getV A:WithBot ℕ):=by
    refine le_antisymm ?_ (Finset.le_max (mem_image_of_mem getV hA))
    rw[Finset.max_le_iff];intro x hx;obtain⟨B,hB,rfl⟩:=Zi.mp hx;exact WithBot.coe_le_coe.mpr (hAmax B hB)
   exact⟨A,hA,by simp only[vMax,hmax];rfl⟩
 have hELR_prop:∀ d∈Icc 1 N,∀ e∈E_LR d,e∈((Icc 1 N).erase c).powersetCard 2/\(∃ A∈Pd d,e⊆A) ∧
   ∃ x y,e={x,y}/\x< c/\c< y/\Nat.gcd (c-x) (y-c)=d:=by
  intro d hd e he;have hd1:=(Zb.mp hd).1;obtain⟨A,hA1,rfl⟩:=Zi.mp he;obtain⟨hAPd,hu1,hv1,hcop⟩:=Za.mp hA1;obtain⟨hAPc,hAd⟩:=Za.mp hAPd;obtain⟨huc,hvN,hAeq⟩:=hgetUV A hAPc;rw[hAd] at huc hvN hAeq
  have hlt1:c-getU A*d< c:=by have:=Nat.mul_pos hu1 hd1;omega
  have hlt2:c< c+getV A*d:=by have:=Nat.mul_pos hv1 hd1;omega
  have hsubA:({c-getU A*d,c+getV A*d}:Zf ℕ)⊆A:=by
   intro z hz;simp only[Zx,Zj] at hz
   rcases hz with rfl|rfl
   ·exact (hAeq _).mpr (Or.inl ⟨getU A,le_rfl,rfl⟩)
   ·exact (hAeq _).mpr (Or.inr ⟨getV A,le_rfl,rfl⟩)
  refine⟨Zz.mpr ⟨fun z hz=>Zw.mpr
   ⟨by simp only[Zx,Zj] at hz;rcases hz with rfl|rfl <;> omega,hPc_sub A hAPc (hsubA hz)⟩,
   by rw[card_insert_of_notMem (Finset.notMem_singleton.mpr (by omega)),card_singleton]⟩,
   ⟨A,hAPd,hsubA⟩,c-getU A*d,c+getV A*d,rfl,hlt1,hlt2,?_⟩
  have h1:c-(c-getU A*d)=getU A*d:=by omega
  have h2:c+getV A*d-c=getV A*d:=by omega
  rw[h1,h2,Nat.gcd_mul_right,hcop.gcd_eq_one,one_mul]
 have hEL_prop:∀ d∈Icc 1 N,∀ e∈E_L d,e∈((Icc 1 N).erase c).powersetCard 2/\(∃ A∈Pd d,e⊆A) ∧
   ∃ x y,e={x,y}/\x< c/\y< c/\x≠y/\Nat.gcd (c-x) (c-y)=d:=by
  intro d hd e he;have hd1:=(Zb.mp hd).1;obtain⟨⟨i,j⟩,hij,rfl⟩:=Zi.mp he;obtain⟨hijP,hiltj,hcop⟩:=Za.mp hij;dsimp only at hiltj hcop ⊢;obtain⟨hi,hj⟩:=Zh.mp hijP;dsimp only at hi hj;have hi1:=(Zb.mp hi).1;have hj_le:=(Zb.mp hj).2;have hi_le:=(Zb.mp hi).2
  obtain⟨A,hAPd,hAu⟩:=huMax_ex d (by omega)
  obtain⟨hAPc,hAd⟩:=Za.mp hAPd;obtain⟨huc,-,hAeq⟩:=hgetUV A hAPc;rw[hAd,hAu] at huc hAeq;have hi_lt:i*d< c:=lt_of_le_of_lt (Yc d hi_le) huc;have hj_lt:j*d< c:=lt_of_le_of_lt (Yc d hj_le) huc
  have hlt1:c-i*d< c:=by have:=Nat.mul_pos hi1 hd1;omega
  have hlt2:c-j*d< c:=by have:=Nat.mul_pos (by omega:0< j) hd1;omega
  have hne:c-i*d≠c-j*d:=by
   have:=Nat.mul_lt_mul_of_pos_right hiltj hd1;omega
  have hsubA:({c-i*d,c-j*d}:Zf ℕ)⊆A:=by
   intro z hz;simp only[Zx,Zj] at hz
   rcases hz with rfl|rfl
   ·exact (hAeq _).mpr (Or.inl ⟨i,hi_le,rfl⟩)
   ·exact (hAeq _).mpr (Or.inl ⟨j,hj_le,rfl⟩)
  refine⟨Zz.mpr ⟨fun z hz=>Zw.mpr
   ⟨by simp only[Zx,Zj] at hz;rcases hz with rfl|rfl <;> omega,hPc_sub A hAPc (hsubA hz)⟩,
   by rw[card_insert_of_notMem (Finset.notMem_singleton.mpr hne),card_singleton]⟩,
   ⟨A,hAPd,hsubA⟩,c-i*d,c-j*d,rfl,hlt1,hlt2,hne,?_⟩
  have h1:c-(c-i*d)=i*d:=by omega
  have h2:c-(c-j*d)=j*d:=by omega
  rw[h1,h2,Nat.gcd_mul_right,hcop.gcd_eq_one,one_mul]
 have hER_prop:∀ d∈Icc 1 N,∀ e∈E_R d,e∈((Icc 1 N).erase c).powersetCard 2/\(∃ A∈Pd d,e⊆A) ∧
   ∃ x y,e={x,y}/\c< x/\c< y/\x≠y/\Nat.gcd (x-c) (y-c)=d:=by
  intro d hd e he;have hd1:=(Zb.mp hd).1;obtain⟨⟨i,j⟩,hij,rfl⟩:=Zi.mp he;obtain⟨hijP,hiltj,hcop⟩:=Za.mp hij;dsimp only at hiltj hcop ⊢;obtain⟨hi,hj⟩:=Zh.mp hijP;dsimp only at hi hj;have hi1:=(Zb.mp hi).1;have hj_le:=(Zb.mp hj).2;have hi_le:=(Zb.mp hi).2
  obtain⟨A,hAPd,hAv⟩:=hvMax_ex d (by omega)
  obtain⟨hAPc,hAd⟩:=Za.mp hAPd;obtain⟨-,hvN,hAeq⟩:=hgetUV A hAPc;rw[hAd,hAv] at hvN hAeq
  have hlt1:c< c+i*d:=by have:=Nat.mul_pos hi1 hd1;omega
  have hlt2:c< c+j*d:=by have:=Nat.mul_pos (by omega:0< j) hd1;omega
  have hne:c+i*d≠c+j*d:=by
   have:=Nat.mul_lt_mul_of_pos_right hiltj hd1;omega
  have hsubA:({c+i*d,c+j*d}:Zf ℕ)⊆A:=by
   intro z hz;simp only[Zx,Zj] at hz
   rcases hz with rfl|rfl
   ·exact (hAeq _).mpr (Or.inr ⟨i,hi_le,rfl⟩)
   ·exact (hAeq _).mpr (Or.inr ⟨j,hj_le,rfl⟩)
  refine⟨Zz.mpr ⟨fun z hz=>Zw.mpr
   ⟨by simp only[Zx,Zj] at hz;rcases hz with rfl|rfl <;> omega,hPc_sub A hAPc (hsubA hz)⟩,
   by rw[card_insert_of_notMem (Finset.notMem_singleton.mpr hne),card_singleton]⟩,
   ⟨A,hAPd,hsubA⟩,c+i*d,c+j*d,rfl,hlt1,hlt2,hne,?_⟩
  have h1:c+i*d-c=i*d:=by omega
  have h2:c+j*d-c=j*d:=by omega
  rw[h1,h2,Nat.gcd_mul_right,hcop.gcd_eq_one,one_mul]
 let Ed:ℕ->Zf (Zf ℕ):=fun d=>E_LR d∪E_L d∪E_R d
 have hgcd_Ed:∀ d∈Icc 1 N,∀ e∈Ed d,∀ x y,e={x,y}->x≠y->Nat.gcd (max c x-min c x) (max c y-min c y)=d:=by
  intro d hd e he x y hxy hnexy
  rcases Zd.mp he with h12|h3
  ·rcases Zd.mp h12 with h1|h2
   ·obtain⟨-,-,a,b,heq,ha,hb,hg⟩:=hELR_prop d hd e h1
    have hax:a∈({x,y}:Zf ℕ):=by rw[←hxy,heq];simp
    have hbx:b∈({x,y}:Zf ℕ):=by rw[←hxy,heq];simp
    simp only[Zx,Zj] at hax hbx
    rcases hax with rfl|rfl <;> rcases hbx with rfl|rfl
    ·omega
    ·rw[Yk ha.le,Yj ha.le,Yi hb.le,Yl hb.le];exact hg
    ·rw[Yi hb.le,Yl hb.le,Yk ha.le,Yj ha.le,Nat.gcd_comm];exact hg
    ·omega
   ·obtain⟨-,-,a,b,heq,ha,hb,hnab,hg⟩:=hEL_prop d hd e h2
    have hax:a∈({x,y}:Zf ℕ):=by rw[←hxy,heq];simp
    have hbx:b∈({x,y}:Zf ℕ):=by rw[←hxy,heq];simp
    simp only[Zx,Zj] at hax hbx
    rcases hax with rfl|rfl <;> rcases hbx with rfl|rfl
    ·exact absurd rfl hnab
    ·rw[Yk ha.le,Yj ha.le,Yk hb.le,Yj hb.le];exact hg
    ·rw[Yk hb.le,Yj hb.le,Yk ha.le,Yj ha.le,Nat.gcd_comm];exact hg
    ·exact absurd rfl hnab
  ·obtain⟨-,-,a,b,heq,ha,hb,hnab,hg⟩:=hER_prop d hd e h3
   have hax:a∈({x,y}:Zf ℕ):=by rw[←hxy,heq];simp
   have hbx:b∈({x,y}:Zf ℕ):=by rw[←hxy,heq];simp
   simp only[Zx,Zj] at hax hbx
   rcases hax with rfl|rfl <;> rcases hbx with rfl|rfl
   ·exact absurd rfl hnab
   ·rw[Yi ha.le,Yl ha.le,Yi hb.le,Yl hb.le];exact hg
   ·rw[Yi hb.le,Yl hb.le,Yi ha.le,Yl ha.le,Nat.gcd_comm];exact hg
   ·exact absurd rfl hnab
 have hEd_card:∀ d∈Icc 1 N,(Ed d).card=(E_LR d).card+(E_L d).card+(E_R d).card:=by
  intro d hd
  have h12:Disjoint (E_LR d) (E_L d):=by
   rw[Zk];intro e h1 h2;obtain⟨-,-,x₁,y₁,he1,hx1,hy1,-⟩:=hELR_prop d hd e h1;obtain⟨-,-,x₂,y₂,he2,hx2,hy2,-⟩:=hEL_prop d hd e h2
   have:y₁∈({x₂,y₂}:Zf ℕ):=by rw[←he2,he1];simp
   simp only[Zx,Zj] at this;omega
  have h123:Disjoint (E_LR d∪E_L d) (E_R d):=by
   rw[Zk];intro e h12' h3;obtain⟨-,-,x₃,y₃,he3,hx3,hy3,-⟩:=hER_prop d hd e h3
   rcases Zd.mp h12' with h1|h2
   ·obtain⟨-,-,x₁,y₁,he1,hx1,-,-⟩:=hELR_prop d hd e h1
    have:x₁∈({x₃,y₃}:Zf ℕ):=by rw[←he3,he1];simp
    simp only[Zx,Zj] at this;omega
   ·obtain⟨-,-,x₂,y₂,he2,hx2,-,-⟩:=hEL_prop d hd e h2
    have:x₂∈({x₃,y₃}:Zf ℕ):=by rw[←he3,he2];simp
    simp only[Zx,Zj] at this;omega
  rw[Zq h123,Zq h12]
 have hEd_disj:Set.PairwiseDisjoint ((Icc 1 N):Set ℕ) Ed:=by
  intro d₁ hd₁ d₂ hd₂ hne;simp only[Function.onFun];rw[Zk];intro e he1 he2
  have he_mem:e∈((Icc 1 N).erase c).powersetCard 2:=by
   rcases Zd.mp he1 with h12|h3
   ·rcases Zd.mp h12 with h1|h2
    ·exact (hELR_prop d₁ (Zc.mp hd₁) e h1).1
    ·exact (hEL_prop d₁ (Zc.mp hd₁) e h2).1
   ·exact (hER_prop d₁ (Zc.mp hd₁) e h3).1
  obtain⟨x,y,hnexy,hxy⟩:=card_eq_two.mp (Zz.mp he_mem).2
  exact hne ((hgcd_Ed d₁ (Zc.mp hd₁) e he1 x y hxy hnexy).symm.trans
   (hgcd_Ed d₂ (Zc.mp hd₂) e he2 x y hxy hnexy))
 refine⟨(Icc 1 N).biUnion Ed,?_,?_,?_,?_⟩
 ·exact biUnion_subset.mpr fun d hd e he=>by
   rcases Zd.mp he with h12|h3
   ·rcases Zd.mp h12 with h1|h2
    ·exact (hELR_prop d hd e h1).1
    ·exact (hEL_prop d hd e h2).1
   ·exact (hER_prop d hd e h3).1
 ·intro e he
  obtain⟨d,hd,heEd⟩:=mem_biUnion.mp he
  have hexA:∃ A∈Pd d,e⊆A:=by
   rcases Zd.mp heEd with h12|h3
   ·rcases Zd.mp h12 with h1|h2
    ·exact (hELR_prop d hd e h1).2.1
    ·exact (hEL_prop d hd e h2).2.1
   ·exact (hER_prop d hd e h3).2.1
  obtain⟨A,hAPd,hsub⟩:=hexA;exact⟨A,(Za.mp hAPd).1,hsub⟩
 ·intro e he x y hxy hnexy
  obtain⟨d,hd,heEd⟩:=mem_biUnion.mp he
  have hexA:∃ A∈Pd d,e⊆A:=by
   rcases Zd.mp heEd with h12|h3
   ·rcases Zd.mp h12 with h1|h2
    ·exact (hELR_prop d hd e h1).2.1
    ·exact (hEL_prop d hd e h2).2.1
   ·exact (hER_prop d hd e h3).2.1
  obtain⟨A,hAPd,-⟩:=hexA;obtain⟨hAPc,hAd⟩:=Za.mp hAPd;obtain⟨hd1,-,x₀,k,hk2,hX⟩:=hstep A hAPc;rw[hAd] at hd1 hX;exact⟨A,hAPc,x₀,d,k,hk2,hd1,hX,hgcd_Ed d hd e heEd x y hxy hnexy⟩
 ·have hPc_part:P_c.card=∑ d∈Icc 1 N,(Pd d).card:=by
   rw[←card_biUnion]
   ·congr 1;ext A;simp only[Pd,mem_biUnion,Zb,Za]
    constructor
    ·intro hA;obtain⟨h1,h2,-⟩:=hstep A hA;exact⟨step A,⟨h1,h2⟩,hA,rfl⟩
    ·rintro⟨_,_,hA,_⟩;exact hA
   ·intro d₁ _ d₂ _ hne;simp only[Function.onFun];rw[Zk]
    intro A h1 h2;exact hne ((Za.mp h1).2.symm.trans (Za.mp h2).2)
  have hEP_card:((Icc 1 N).biUnion Ed).card =∑ d∈Icc 1 N,((E_LR d).card+(E_L d).card+(E_R d).card):=by rw[card_biUnion hEd_disj,Finset.sum_congr rfl hEd_card]
  have hper_d:∀ d∈Icc 1 N,(11/10:ℝ)*((Pd d).card:ℝ)≤((E_LR d).card:ℝ)+((E_L d).card:ℝ)+((E_R d).card:ℝ) +120*((N:ℝ)/(d:ℝ))*(log (N:ℝ)+2):=by
   intro d hd
   exact VkSurplus N c d hN hc hd (Pd d) getU getV fun A hA=>by
    obtain⟨hAPc,hAd⟩:=Za.mp hA
    have:=hgetUV A hAPc;rwa[hAd] at this
  have h1:(11/10:ℝ)*(P_c.card:ℝ)=∑ d∈Icc 1 N,(11/10:ℝ)*((Pd d).card:ℝ):=by
   have hcast:(P_c.card:ℝ)=∑ d∈Icc 1 N,((Pd d).card:ℝ):=by exact_mod_cast hPc_part
   rw [hcast,Finset.mul_sum]
  have hEP_R:(((Icc 1 N).biUnion Ed).card:ℝ) =∑ d∈Icc 1 N,(((E_LR d).card:ℝ)+((E_L d).card:ℝ)+((E_R d).card:ℝ)):=by exact_mod_cast hEP_card
  have h2:∑ d∈Icc 1 N,(11/10:ℝ)*((Pd d).card:ℝ) ≤(∑ d∈Icc 1 N,(((E_LR d).card:ℝ)+((E_L d).card:ℝ)+((E_R d).card:ℝ))) +∑ d∈Icc 1 N,(120*((N:ℝ)/(d:ℝ))*(log (N:ℝ)+2)):=by
   rw[←Finset.sum_add_distrib]
   exact Finset.sum_le_sum fun d hd=>by linarith[hper_d d hd]
  have h3:∑ d∈Icc 1 N,(120*((N:ℝ)/(d:ℝ))*(log (N:ℝ)+2)) =120*(N:ℝ)*(log (N:ℝ)+2)*∑ d∈Icc 1 N,(1:ℝ)/(d:ℝ):=by
   rw[Finset.mul_sum];refine Finset.sum_congr rfl fun d _=>?_;ring
  have hlog_nn:0≤ log (N:ℝ):=Real.log_nonneg (by exact_mod_cast hN)
  have h4:=Zp (Q0 N hN)
   (show (0:ℝ)≤120*(N:ℝ)*(log (N:ℝ)+2) by positivity)
  nlinarith
lemma VjSurplus (N c:ℕ) (hN:1≤ N) (hc:c∈Icc 1 N)
  (P_c Q_c:Zf (Zf ℕ))
  (hF:Zt N (P_c∪Q_c))
  (hdisj:Disjoint P_c Q_c)
  (hPc:∀ A∈P_c,IsAP A/\2≤ A.card/\c∈A)
  (hQc:∀ S∈Q_c,¬ IsAP S/\c∈S) :
  (Q_c.card:ℝ)+(11/10:ℝ)*(P_c.card:ℝ)≤(N:ℝ)^2/2+200*(N:ℝ)*(log (N:ℝ)+2)^2:=by
 classical
 have hQ_ex:∀ S∈Q_c,∃ e∈Qs c S,True:=by
  intro S hS;obtain⟨x,y,hxS,hyS,hxc,hyc,hxy,hbad⟩:=Vs (hQc S hS).2 (hQc S hS).1
  refine⟨{x,y},(Wm c S {x,y}).mpr ⟨by simp[hxc.symm,hyc.symm],?_,hbad⟩,trivial⟩
  rw[card_insert_of_notMem (Finset.notMem_singleton.mpr hxy),card_singleton]
 let eQ:Zf ℕ->Zf ℕ:=fun S=>if hS:S∈Q_c then (hQ_ex S hS).choose else ∅
 have heQ:∀ S∈Q_c,eQ S∈Qs c S:=by
  intro S hS;exact ((by simpa only [eQ,dif_pos hS] using (hQ_ex S hS).choose_spec):_/\True).1
 set Eq:=Q_c.image eQ
 have hEq_card:Eq.card=Q_c.card:=by
  refine card_image_of_injOn fun S hS T hT heq=>?_
  by_contra hST;have hS':=Zc.mp hS;have hT':=Zc.mp hT;have hdisj_bp:=W6 hF (Zg _ hS') (Zg _ hT') hST (hQc T hT').2;exact Zk.mp hdisj_bp (heQ S hS') (heq ▸ heQ T hT')
 have hEq_sub:Eq⊆((Icc 1 N).erase c).powersetCard 2:=by intro e he;obtain⟨S,hS,rfl⟩:=Zi.mp he;exact Wd (Zy.mp (hF.1 (Zg _ hS))) (heQ S hS)
 obtain⟨E_P,hEP_sub,hEP_ap,-,hPc_bd⟩:=WxSurplus N c hN hc P_c
  (fun A hA=>Zy.mp (hF.1 (Ze _ hA))) hPc
 have hEq_disj_EP:Disjoint Eq E_P:=by
  rw[Zk];intro e heQ' heEP;obtain⟨S,hSQ,rfl⟩:=Zi.mp heQ';obtain⟨A,hAPc,hsubA⟩:=hEP_ap _ heEP
  have hSA:S≠A:=fun h=>Zk.mp hdisj hAPc (h ▸ hSQ)
  exact Qt hF (Zg _ hSQ) (Ze _ hAPc)
   hSA (hPc A hAPc).2.2 (heQ S hSQ) hsubA
 have hpack:Q_c.card+E_P.card≤(N-1).choose 2:=by
  calc Q_c.card+E_P.card=Eq.card+E_P.card:=by rw[hEq_card]
    _=(Eq∪E_P).card:=(Zq hEq_disj_EP).symm
    _≤(((Icc 1 N).erase c).powersetCard 2).card:=Zm (Zu hEq_sub hEP_sub)
    _=(N-1).choose 2:=by rw[card_powersetCard,card_erase_of_mem hc,Nat.card_Icc];simp
 have hpackR:(Q_c.card:ℝ)+(E_P.card:ℝ)≤(N:ℝ)^2/2:=by
  have h1:(Q_c.card:ℝ)+(E_P.card:ℝ)≤(((N-1).choose 2:ℕ):ℝ):=by exact_mod_cast hpack
  have h2:2*(N-1).choose 2≤ N^2:=by
   rw[Nat.choose_two_right,Nat.mul_div_cancel' (Nat.even_mul_pred_self (N-1)).two_dvd]
   calc (N-1)*(N-1-1)≤ N*N:=Nat.mul_le_mul (Nat.sub_le N 1) (by omega)
     _=N^2:=by ring
  have h2R:2*(((N-1).choose 2:ℕ):ℝ)≤(N:ℝ)^2:=by exact_mod_cast h2
  linarith
 linarith
/-- Near-maximal centered-only branch: the crooked rows alone have density
arbitrarily close to one half. Actual admissibility, no proxy family. -/
theorem eventually_centered_only_dense (ε:ℝ)(hε:0<ε):
  ∀ᶠ N:ℕ in Filter.atTop,∀(c:ℕ)(P_c Q_c:Finset (Finset ℕ)),
    c∈Icc 1 N→Erdos272.IsArithInterSet N (P_c∪Q_c)→Disjoint P_c Q_c→
    (∀ A∈P_c,IsAP A /\ 2≤A.card /\ c∈A)→
    (∀ S∈Q_c,¬IsAP S /\ c∈S)→
    (N:ℝ)^2/2-100*(N:ℝ)^((5:ℝ)/3)≤(Q_c.card:ℝ)+(P_c.card:ℝ)→
    (1/2-ε)*(N:ℝ)^2≤(Q_c.card:ℝ):=by
 have hNevent:=Filter.eventually_ge_atTop (1:ℕ)
 have hlogevent:=Wr (ε:=(1:ℝ)/10) (by norm_num)
 have hsmall:=Qi (a:=(6:ℝ)/5) (b:=(5:ℝ)/3) (C:=20) (by norm_num)
 have hscale:=Qi (a:=(5:ℝ)/3) (b:=(2:ℝ)) (C:=1200/ε) (by norm_num)
 filter_upwards [hNevent,hlogevent,hsmall,hscale] with N hN hlog h65 h53
 have hNpos:0<(N:ℝ):=by exact_mod_cast (by omega:0<N)
 have hlog0:0≤log (N:ℝ)+2:=by
   have hL:=Real.log_nonneg (show (1:ℝ)≤(N:ℝ) by exact_mod_cast hN)
   linarith
 have hsq:(log (N:ℝ)+2)^2≤((N:ℝ)^((1:ℝ)/10))^2:=
   pow_le_pow_left₀ hlog0 hlog 2
 have hpow:((N:ℝ)^((1:ℝ)/10))^2=(N:ℝ)^((1:ℝ)/5):=by
   rw [←Real.rpow_natCast,←Real.rpow_mul hNpos.le];norm_num
 have hmul:(N:ℝ)*(N:ℝ)^((1:ℝ)/5)=(N:ℝ)^((6:ℝ)/5):=by
   calc
     (N:ℝ)*(N:ℝ)^((1:ℝ)/5)=(N:ℝ)^(1:ℝ)*(N:ℝ)^((1:ℝ)/5):=by rw [Real.rpow_one]
     _=(N:ℝ)^((1:ℝ)+1/5):=(Real.rpow_add hNpos _ _).symm
     _=_:=by norm_num
 rw [hpow] at hsq
 have herr:200*(N:ℝ)*(log (N:ℝ)+2)^2≤10*(N:ℝ)^((5:ℝ)/3):=by
   have hh:=mul_le_mul_of_nonneg_left hsq hNpos.le
   rw [hmul] at hh
   linarith only [hh,h65]
 have habsorb:1200*(N:ℝ)^((5:ℝ)/3)≤ε*(N:ℝ)^2:=by
   rw [Real.rpow_two] at h53
   have hh:=mul_le_mul_of_nonneg_right h53 hε.le
   have he:(1200/ε*(N:ℝ)^((5:ℝ)/3))*ε=1200*(N:ℝ)^((5:ℝ)/3):=by
     field_simp [hε.ne']
   rw [he] at hh
   nlinarith only [hh]
 intro c P_c Q_c hc hF hdisj hPc hQc hnear
 have hmain:=VjSurplus N c hN hc P_c Q_c hF hdisj hPc hQc
 linarith only [hmain,hnear,herr,habsorb]

#print axioms VkSurplus
#print axioms WxSurplus
#print axioms VjSurplus
#print axioms eventually_centered_only_dense
end Erdos272Licensed
