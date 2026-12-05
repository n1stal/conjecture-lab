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
public import Szabo272LicensedPart17

@[expose] public section
namespace Szabo272
open Finset Filter Asymptotics
open Real (log)
lemma Vk (N c d:ℕ) (hN:1≤ N) (hc:c∈Icc 1 N)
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
  (Pd.card:ℝ)≤(E_LR.card:ℝ)+(E_L.card:ℝ)+(E_R.card:ℝ) +110*((N:ℝ)/(d:ℝ))*(log (N:ℝ)+2):=by
 intro Pd1 E_LR uMax vMax E_L E_R;have hd1:=(Zb.mp hd).1;have hdN:=(Zb.mp hd).2
 rcases Pd.eq_empty_or_nonempty with hPd0|hPdne
 ·rw[hPd0,card_empty,Nat.cast_zero]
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
 have hamgm:(44/100:ℝ)*(uMax:ℝ)*(vMax:ℝ) ≤(28/100:ℝ)*(uMax:ℝ)^2+(28/100:ℝ)*(vMax:ℝ)^2:=by nlinarith[sq_nonneg ((uMax:ℝ)-(vMax:ℝ))]
 nlinarith[Zo hNd_le (show (0:ℝ)≤ log (N:ℝ)+2 by linarith),Zp hlog_Nd (show (0:ℝ)≤(Nd:ℝ) by positivity)]

end Szabo272
