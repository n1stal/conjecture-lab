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
public import Szabo272LicensedPart22

@[expose] public section
namespace Szabo272
open Finset Filter Asymptotics
open Real (log)
lemma Kb (scale w ua v y m1:ℝ) (hsc:0< scale)
  (hw:0≤ w) (hua:0≤ ua) (hv:v≤ y) (hy1:y≤1)
  (hm1:0≤ m1) (hm1_1:m1≤1) (hw1:w≤1)
  (hpos_case:ua=0\/(m1-1/scale≤ w/\ua+w≤1-y+1/scale)) :
  (ua*v+(43/100:ℝ)*w*v-(285/1000:ℝ)*w^2-(57/100:ℝ)*w*ua)*scale^2 ≤ max ((43/100*y)^2/(114/100)) (y-y^2-(57/100)*m1+(57/200)*m1^2)*scale^2 +3*scale:=by
 have hv_sub:ua*v+(43/100:ℝ)*w*v≤ ua*y+(43/100:ℝ)*w*y:=by nlinarith
 rcases hpos_case with hua0|⟨hW_lb,hua_ub⟩
 ·rw[hua0] at hv_sub ⊢
  have h1:(43/100:ℝ)*w*y-(285/1000:ℝ)*w^2≤(43/100*y)^2/(114/100):=by nlinarith[sq_nonneg (w-(43/57:ℝ)*y)]
  have h2:=h1.trans (Ym _ (y-y^2-(57/100)*m1+(57/200)*m1^2))
  have hmul:=Zo (by linarith :0*v+(43/100:ℝ)*w*v-(285/1000:ℝ)*w^2-(57/100:ℝ)*w*0 ≤ max ((43/100*y)^2/(114/100)) (y-y^2-(57/100)*m1+(57/200)*m1^2)) (sq_nonneg scale)
  linarith
 ·by_cases hcase:y≤(57/100:ℝ)*w
  ·have h1:ua*y+(43/100:ℝ)*w*y-(285/1000:ℝ)*w^2-(57/100:ℝ)*w*ua ≤(43/100:ℝ)*w*y-(285/1000:ℝ)*w^2:=by nlinarith
   have h2:(43/100:ℝ)*w*y-(285/1000:ℝ)*w^2≤(43/100*y)^2/(114/100):=by nlinarith[sq_nonneg (w-(43/57:ℝ)*y)]
   have h3:=(h1.trans h2).trans (Ym _ (y-y^2-(57/100)*m1+(57/200)*m1^2))
   have hmul:=Zo (by linarith :ua*v+(43/100:ℝ)*w*v-(285/1000:ℝ)*w^2-(57/100:ℝ)*w*ua ≤ max ((43/100*y)^2/(114/100)) (y-y^2-(57/100)*m1+(57/200)*m1^2)) (sq_nonneg scale)
   linarith
  ·push Not at hcase
   have h1:ua*(y-(57/100:ℝ)*w)≤(1-y-w+1/scale)*(y-(57/100:ℝ)*w):=by nlinarith
   have h2:(1-y-w+1/scale)*(y-(57/100:ℝ)*w)+(43/100:ℝ)*w*y-(285/1000:ℝ)*w^2 =y-y^2-(57/100:ℝ)*w+(57/200:ℝ)*w^2+(1/scale)*(y-(57/100:ℝ)*w):=by ring
   have h3:(-(57/100:ℝ)*w+(57/200:ℝ)*w^2) -
     (-(57/100:ℝ)*m1+(57/200:ℝ)*m1^2)≤2/scale:=by
    have hdiff:(-(57/100:ℝ)*w+(57/200:ℝ)*w^2) -
      (-(57/100:ℝ)*m1+(57/200:ℝ)*m1^2) =
      (57/200:ℝ)*(m1-w)*(2-w-m1):=by ring
    have h2s:2/scale=2*(1/scale):=by ring
    rw[hdiff]
    rcases le_or_gt (m1-w) 0 with hneg|hpos
    ·have:(57/200:ℝ)*(m1-w)*(2-w-m1)≤0:=by nlinarith
     linarith[show (0:ℝ)≤2/scale by positivity]
    ·have hle:(57/200:ℝ)*(m1-w)*(2-w-m1)≤(57/200:ℝ)*(1/scale)*2:=by
      nlinarith[show (0:ℝ)≤1/scale by positivity]
     linarith[show (0:ℝ)≤1/scale by positivity]
   have h4:(1/scale)*(y-(57/100:ℝ)*w)≤1/scale:=by
    nlinarith[show (0:ℝ)≤1/scale by positivity]
   have h3s:3/scale=1/scale+2/scale:=by ring
   have h5:ua*v+(43/100:ℝ)*w*v-(285/1000:ℝ)*w^2-(57/100:ℝ)*w*ua ≤(y-y^2-(57/100:ℝ)*m1+(57/200:ℝ)*m1^2)+3/scale:=by linarith
   have h6:ua*v+(43/100:ℝ)*w*v-(285/1000:ℝ)*w^2-(57/100:ℝ)*w*ua ≤ max ((43/100*y)^2/(114/100)) (y-y^2-(57/100)*m1+(57/200)*m1^2)+3/scale :=h5.trans (add_le_add (Yn _ _) le_rfl);have hmul:=Zo h6 (sq_nonneg scale)
   have h3eq:(3/scale)*scale^2=3*scale:=by field_simp
   linarith
lemma Xy (N c L₁ R₁ d:ℕ) (hN:1≤ N) (hc:c∈Icc 1 N)
  (hL1:1≤ L₁) (hLR1:L₁≤ R₁) (hR1c:R₁< c) (hd:d∈Icc 1 N)
  (Pd:Zf (Zf ℕ)) (getU getV:Zf ℕ->ℕ)
  (hUV:∀ A∈Pd,getU A*d< c/\c+getV A*d≤ N ∧
   (∀ x,x∈A↔(∃ i≤ getU A,x=c-i*d)\/(∃ j≤ getV A,x=c+j*d)))
  (hPd_hit:∀ A∈Pd,(A∩Icc L₁ R₁).Nonempty) :
  let uMax:=(Pd.image getU).max.unbotD 0
  let A1:=Icc L₁ R₁
  let Pd1_hit:=Pd.filter (fun A=>1≤ getU A/\1≤ getV A/\Nat.Coprime (getU A) (getV A)/\c-getU A*d∈A1)
  let E_LR_hit:=Pd1_hit.image (fun A=>({c-getU A*d,c+getV A*d}:Zf ℕ))
  let E_L_hit:=(((Icc 1 uMax) ×ˢ (Icc 1 uMax)).filter
   (fun z=>z.1< z.2/\Nat.Coprime z.1 z.2/\(c-z.1*d∈A1\/c-z.2*d∈A1))).image
   (fun z=>({c-z.1*d,c-z.2*d}:Zf ℕ))
  let m1:ℝ:=((R₁-L₁+1:ℕ):ℝ)/(N:ℝ)
  let y:ℝ:=((N-c:ℕ):ℝ)/(N:ℝ)
  (Pd.card:ℝ)≤(E_LR_hit.card:ℝ)+(E_L_hit.card:ℝ) +max ((43/100*y)^2/(114/100)) (y-y^2-(57/100)*m1+(57/200)*m1^2) *((N:ℝ)^2/(d:ℝ)^2) +190*((N:ℝ)/(d:ℝ))*(log (N:ℝ)+2):=by
 intro uMax A1 Pd1_hit E_LR_hit E_L_hit m1 y;have hd1:=(Zb.mp hd).1;have hdN:=(Zb.mp hd).2
 have hd_pos:(0:ℝ)<(d:ℝ):=by exact_mod_cast hd1
 have hN_pos:(0:ℝ)<(N:ℝ):=by exact_mod_cast (by omega:0< N)
 have hlog_nn:0≤ log (N:ℝ):=Real.log_nonneg (by exact_mod_cast hN)
 have hmax_nn:0≤ max ((43/100*y)^2/(114/100)) (y-y^2-(57/100)*m1+(57/200)*m1^2) :=le_trans (by positivity) (Ym _ _)
 rcases Pd.eq_empty_or_nonempty with hPd0|hPdne
 ·rw[hPd0,card_empty,Nat.cast_zero];positivity
 have huMax_ex:1≤ uMax->∃ A∈Pd,getU A=uMax:=by
  intro hu;obtain⟨A,hA,hAmax⟩:=exists_max_image Pd getU hPdne
  have hmax:(Pd.image getU).max=(getU A:WithBot ℕ):=by
   refine le_antisymm ?_ (Finset.le_max (mem_image_of_mem getU hA))
   rw[Finset.max_le_iff];intro x hx;obtain⟨B,hB,rfl⟩:=Zi.mp hx;exact WithBot.coe_le_coe.mpr (hAmax B hB)
  exact⟨A,hA,by simp only[uMax,hmax];rfl⟩
 have huMax_le:∀ A∈Pd,getU A≤ uMax:=by
  intro A hA;obtain⟨B,hB,hBmax⟩:=exists_max_image Pd getU hPdne
  have hmax:(Pd.image getU).max=(getU B:WithBot ℕ):=by
   refine le_antisymm ?_ (Finset.le_max (mem_image_of_mem getU hB))
   rw[Finset.max_le_iff];intro x hx;obtain⟨C,hC,rfl⟩:=Zi.mp hx;exact WithBot.coe_le_coe.mpr (hBmax C hC)
  have:uMax=getU B:=by simp only[uMax,hmax];rfl
  rw[this];exact hBmax A hA
 set Nd:=N/d;have hNd1:1≤ Nd:=Nat.div_pos hdN hd1;have hNd_le:(Nd:ℝ)≤(N:ℝ)/(d:ℝ):=Nat.cast_div_le
 have hlog_Nd:log (Nd:ℝ)≤ log (N:ℝ) :=Real.log_le_log (by exact_mod_cast hNd1) (by exact_mod_cast Nat.div_le_self N d)
 have hlog_Nd_nn:0≤ log (Nd:ℝ):=Real.log_nonneg (by exact_mod_cast hNd1)
 have hcN:=(Zb.mp hc).2
 have hgetU_ge:∀ A∈Pd,c-R₁≤ getU A*d/\1≤ getU A:=by
  intro A hA;obtain⟨huc,-,hAeq⟩:=hUV A hA;obtain⟨z,hz⟩:=hPd_hit A hA;obtain⟨hzA,hzA1⟩:=Zn.mp hz;have hzR:=(Zb.mp hzA1).2
  have h1:c-R₁≤ getU A*d:=by
   rcases (hAeq z).mp hzA with ⟨i,hi,rfl⟩|⟨j,-,rfl⟩
   ·have:=Yc d hi;omega
   ·omega
  have h2:1≤ getU A:=by
   rcases Nat.eq_zero_or_pos (getU A) with h0|hpos
   ·rw[h0,zero_mul] at h1;omega
   ·exact hpos
  exact⟨h1,h2⟩
 have huMax_pos:1≤ uMax:=by obtain⟨A,hA⟩:=hPdne;exact (hgetU_ge A hA).2.trans (huMax_le A hA)
 obtain⟨A_u,hAu_mem,hAu_eq⟩:=huMax_ex huMax_pos
 have huMax_c:uMax*d< c:=by have:=(hUV A_u hAu_mem).1;rwa[hAu_eq] at this
 have huMax_Nd:uMax≤ Nd:=(Nat.le_div_iff_mul_le hd1).mpr (by omega)
 set V:=(N-c)/d;have hV_Nd:V≤ Nd:=Nat.div_le_div_right (Nat.sub_le N c)
 have hV_le:(V:ℝ)≤ y*((N:ℝ)/(d:ℝ)):=by
  have h1:(V:ℝ)≤((N-c:ℕ):ℝ)/(d:ℝ):=Nat.cast_div_le
  dsimp only[y];linarith[show ((N-c:ℕ):ℝ)/(N:ℝ)*((N:ℝ)/(d:ℝ))=((N-c:ℕ):ℝ)/(d:ℝ) by field_simp]
 set u_min:=(c-R₁+d-1)/d
 have hu_min_pos:1≤ u_min:=by
  dsimp only[u_min];exact Nat.div_pos (by omega) hd1
 have hu_min_iff:∀ i:ℕ,i*d< c->(c-i*d≤ R₁↔u_min≤ i):=by
  intro i _
  have h1:c-R₁≤ u_min*d:=by
   have:=Nat.lt_mul_div_succ (c-R₁+d-1) hd1
   have:c-R₁+d-1<(u_min+1)*d:=by rw[mul_comm];exact this
   have:(u_min+1)*d=u_min*d+d:=by ring
   omega
  have h2:(u_min-1)*d< c-R₁:=by
   have:u_min*d≤ c-R₁+d-1:=Nat.div_mul_le_self _ d
   have:u_min*d=(u_min-1)*d+d:=by
    have:=Nat.sub_add_cancel hu_min_pos;conv_lhs=>rw[←this];ring
   omega
  constructor
  ·intro hle
   by_contra hlt
   have:i≤ u_min-1:=by omega
   have:=Yc d this;omega
  ·intro hge
   have:=Yc d hge;omega
 have hu_min_le_uMax:u_min≤ uMax:=by
  have:=(hgetU_ge A_u hAu_mem).1;rw[hAu_eq] at this
  exact (hu_min_iff uMax huMax_c).mp (by omega)
 set u_top:=(c-L₁)/d;set u_end:=min uMax u_top
 have hu_top_iff:∀ i:ℕ,i*d< c->(L₁≤ c-i*d↔i≤ u_top):=by intro i _;dsimp only[u_top];rw[Nat.le_div_iff_mul_le hd1];omega
 have hu_min_le_end:u_min≤ u_end:=by
  obtain⟨z,hz⟩:=hPd_hit A_u hAu_mem;obtain⟨hzA,hzA1⟩:=Zn.mp hz;have hzI:=Zb.mp hzA1
  rcases ((hUV A_u hAu_mem).2.2 z).mp hzA with ⟨i,hi,rfl⟩|⟨j,-,rfl⟩
  ·have hic:i*d< c:=lt_of_le_of_lt (Yc d (by rw[hAu_eq] at hi;exact hi)) huMax_c
   have h1:=(hu_min_iff i hic).mp hzI.2;have h2:=(hu_top_iff i hic).mp hzI.1;rw[hAu_eq] at hi;exact le_min (h1.trans hi) (h1.trans h2)
  ·omega
 set W:=u_end+1-u_min;set U_ab:=uMax-u_end;have hu_end_le1:u_end≤ uMax:=Yp _ _;have hu_end_le2:u_end≤ u_top:=Yq _ _
 have hW_eq:u_min-1+W=u_end:=by dsimp only[W];omega
 have hUab_eq:u_end+U_ab=uMax:=by dsimp only[U_ab];omega
 have hW_pos:1≤ W:=by dsimp only[W];omega
 have hW_Nd:u_min-1+W≤ Nd:=by omega
 have hUab_Nd:u_end+U_ab≤ Nd:=by omega
 have hinj_UV:Set.InjOn (fun A=>(getU A,getV A)) (Pd:Set (Zf ℕ)):=by intro A hA B hB heq;have h1:getU A=getU B:=congrArg Prod.fst heq;have h2:getV A=getV B:=congrArg Prod.snd heq;ext x;rw[(hUV A (Zc.mp hA)).2.2 x,(hUV B (Zc.mp hB)).2.2 x,h1,h2]
 have hELR_eq:E_LR_hit.card=Pd1_hit.card:=by
  refine card_image_of_injOn fun A hA B hB heq=>?_
  obtain⟨hAPd,huA,hvA,-,-⟩:=Za.mp (Zc.mp hA);obtain⟨hBPd,huB,hvB,-,-⟩:=Za.mp (Zc.mp hB);have hucA:=(hUV A hAPd).1;have hucB:=(hUV B hBPd).1
  have h1:c-getU A*d< c:=by have:=Nat.mul_pos huA hd1;omega
  have h2:c< c+getV A*d:=by have:=Nat.mul_pos hvA hd1;omega
  have h3:c-getU B*d< c:=by have:=Nat.mul_pos huB hd1;omega
  have h4:c< c+getV B*d:=by have:=Nat.mul_pos hvB hd1;omega
  have hm1:c-getU A*d∈({c-getU B*d,c+getV B*d}:Zf ℕ):=by rw[←heq];simp
  have hm2:c+getV A*d∈({c-getU B*d,c+getV B*d}:Zf ℕ):=by rw[←heq];simp
  simp only[Zx,Zj] at hm1 hm2
  have hu_eq:getU A=getU B:=Nat.eq_of_mul_eq_mul_right hd1 (by omega)
  have hv_eq:getV A=getV B:=Nat.eq_of_mul_eq_mul_right hd1 (by omega)
  exact hinj_UV (Zc.mpr hAPd) (Zc.mpr hBPd) (Prod.ext hu_eq hv_eq)
 set Pd_v0:=Pd.filter (fun A=>getV A=0)
 set Pd_nc:=Pd.filter (fun A=>u_min≤ getU A/\getU A≤ u_end/\1≤ getV A/\¬ Nat.Coprime (getU A) (getV A))
 set Pd_ab:=Pd.filter (fun A=>u_end< getU A/\1≤ getV A)
 have hPd_cov:Pd⊆Pd1_hit∪Pd_v0∪Pd_nc∪Pd_ab:=by
  intro A hA;have hge:=hgetU_ge A hA;have huc:=(hUV A hA).1
  have hu_lo:u_min≤ getU A:=(hu_min_iff (getU A) huc).mp (by omega)
  by_cases hv0:getV A=0
  ·exact Ze _ (Ze _ (Zg _ (Za.mpr ⟨hA,hv0⟩)))
  ·by_cases hab:u_end< getU A
   ·exact Zg _ (Za.mpr ⟨hA,hab,by omega⟩)
   ·by_cases hcop:Nat.Coprime (getU A) (getV A)
    ·refine Ze _ (Ze _ (Ze _
      (Za.mpr ⟨hA,hge.2,by omega,hcop,Zb.mpr ⟨?_,by omega⟩⟩)))
     have:getU A≤ u_top:=by omega
     exact (hu_top_iff (getU A) huc).mpr this
    ·exact Ze _ (Zg _
      (Za.mpr ⟨hA,hu_lo,by omega,by omega,hcop⟩))
 have hPdv0_le:Pd_v0.card≤ Nd+1:=by
  have hmaps:Set.MapsTo (fun A=>(getU A,getV A)) (Pd_v0:Set (Zf ℕ))
    (((Icc 0 Nd) ×ˢ {0}:Zf (ℕ × ℕ)):Set (ℕ × ℕ)):=by
   intro A hA;dsimp only;obtain⟨hAPd,hv0⟩:=Za.mp (Zc.mp hA)
   exact Zc.mpr (Zh.mpr
    ⟨Zb.mpr ⟨Nat.zero_le _,(huMax_le A hAPd).trans huMax_Nd⟩,Zj.mpr hv0⟩)
  exact (card_le_card_of_injOn _ hmaps (hinj_UV.mono (Finset.coe_subset.mpr (Zl _ _)))).trans
   (by simp[Nat.card_Icc])
 have hPdab_le:Pd_ab.card≤ U_ab*V:=by
  have hmaps:Set.MapsTo (fun A=>(getU A,getV A)) (Pd_ab:Set (Zf ℕ))
    (((Icc (u_end+1) uMax) ×ˢ (Icc 1 V):Zf (ℕ × ℕ)):Set (ℕ × ℕ)):=by
   intro A hA;dsimp only;obtain⟨hAPd,hu_gt,hv1⟩:=Za.mp (Zc.mp hA)
   have hv_le:getV A≤ V:=(Nat.le_div_iff_mul_le hd1).mpr (by have:=(hUV A hAPd).2.1;omega)
   exact Zc.mpr (Zh.mpr
    ⟨Zb.mpr ⟨by omega,huMax_le A hAPd⟩,Zb.mpr ⟨hv1,hv_le⟩⟩)
  exact (card_le_card_of_injOn _ hmaps (hinj_UV.mono (Finset.coe_subset.mpr (Zl _ _)))).trans
   (by rw[card_product,Nat.card_Icc,Nat.card_Icc,show uMax+1-(u_end+1)=U_ab by omega];simp)
 have hPdnc_le:(Pd_nc.card:ℝ)≤(43/100:ℝ)*(W:ℝ)*(V:ℝ) +50*(Nd:ℝ)*(log (Nd:ℝ)+2):=by
  let Box:=((Icc ((u_min-1)+1) ((u_min-1)+W)) ×ˢ (Icc (0+1) (0+V))).filter
   (fun z=>1< Nat.gcd z.1 z.2)
  have hmaps:Set.MapsTo (fun A=>(getU A,getV A)) (Pd_nc:Set (Zf ℕ)) (Box:Set (ℕ × ℕ)):=by
   intro A hA;dsimp only;obtain⟨hAPd,hu1,hu2,hv1,hnc⟩:=Za.mp (Zc.mp hA)
   have hv_le:getV A≤ V:=(Nat.le_div_iff_mul_le hd1).mpr (by have:=(hUV A hAPd).2.1;omega)
   have hgpos:0< Nat.gcd (getU A) (getV A):=Nat.gcd_pos_of_pos_left _ (by omega)
   refine Zc.mpr (Za.mpr ⟨Zh.mpr
    ⟨Zb.mpr ⟨by omega,by omega⟩,Zb.mpr ⟨by omega,by omega⟩⟩,?_⟩)
   dsimp only;rw[Nat.Coprime] at hnc;omega
  have hle:(Pd_nc.card:ℝ)≤(Box.card:ℝ):=by exact_mod_cast card_le_card_of_injOn _ hmaps (hinj_UV.mono (Finset.coe_subset.mpr (Zl _ _)))
  exact hle.trans (Wt Nd (u_min-1) W 0 V hNd1 hW_Nd (by omega))
 have hEL_ge:(285/1000:ℝ)*(W:ℝ)^2+(57/100:ℝ)*(W:ℝ)*(U_ab:ℝ) -
   76*(Nd:ℝ)*(log (Nd:ℝ)+2)≤(E_L_hit.card:ℝ):=by
  let S_all:=((Icc 1 uMax) ×ˢ (Icc 1 uMax)).filter
   (fun z=>z.1< z.2/\Nat.Coprime z.1 z.2/\(c-z.1*d∈A1\/c-z.2*d∈A1))
  have hinjL:Set.InjOn (fun z:ℕ × ℕ=>({c-z.1*d,c-z.2*d}:Zf ℕ)) (S_all:Set (ℕ × ℕ)):=by
   intro ⟨i₁,j₁⟩ h1 ⟨i₂,j₂⟩ h2 heq;dsimp only at heq;obtain⟨hP1,hlt1,-⟩:=Za.mp (Zc.mp h1);obtain⟨hP2,hlt2,-⟩:=Za.mp (Zc.mp h2);dsimp only at hlt1 hlt2;have hj1:j₁*d< c:=lt_of_le_of_lt (Yc d (Zb.mp (Zh.mp hP1).2).2) huMax_c;have hj2:j₂*d< c:=lt_of_le_of_lt (Yc d (Zb.mp (Zh.mp hP2).2).2) huMax_c;have hi1:i₁*d< j₁*d:=Nat.mul_lt_mul_of_pos_right hlt1 hd1;have hi2:i₂*d< j₂*d:=Nat.mul_lt_mul_of_pos_right hlt2 hd1
   have hm1:c-i₁*d∈({c-i₂*d,c-j₂*d}:Zf ℕ):=by rw[←heq];simp
   have hm2:c-j₁*d∈({c-i₂*d,c-j₂*d}:Zf ℕ):=by rw[←heq];simp
   simp only[Zx,Zj] at hm1 hm2
   ext <;> dsimp
   ·exact Nat.eq_of_mul_eq_mul_right hd1 (by omega)
   ·exact Nat.eq_of_mul_eq_mul_right hd1 (by omega)
  have hEL_eq:E_L_hit.card=S_all.card:=card_image_of_injOn hinjL
  let T1:=((Icc ((u_min-1)+1) ((u_min-1)+W)) ×ˢ (Icc ((u_min-1)+1) ((u_min-1)+W))).filter
   (fun z=>z.1< z.2/\Nat.gcd z.1 z.2=1)
  let T2:=((Icc ((u_min-1)+1) ((u_min-1)+W)) ×ˢ (Icc (u_end+1) (u_end+U_ab))).filter
   (fun z=>Nat.gcd z.1 z.2=1)
  have hT1_sub:T1⊆S_all:=by
   intro ⟨i,j⟩ hz;obtain⟨hP,hlt,hg⟩:=Za.mp hz;obtain⟨hi,hj⟩:=Zh.mp hP;have hiI:=Zb.mp hi;have hjI:=Zb.mp hj
   have hic:i*d< c:=lt_of_le_of_lt (Yc d (by omega:i≤ uMax)) huMax_c
   have hiA1:c-i*d∈A1:=Zb.mpr
    ⟨(hu_top_iff i hic).mpr (by omega),(hu_min_iff i hic).mpr (by omega)⟩
   exact Za.mpr ⟨Zh.mpr
    ⟨Zb.mpr ⟨by omega,by omega⟩,Zb.mpr ⟨by omega,by omega⟩⟩,hlt,hg,Or.inl hiA1⟩
  have hT2_sub:T2⊆S_all:=by
   intro ⟨i,j⟩ hz;obtain⟨hP,hg⟩:=Za.mp hz;obtain⟨hi,hj⟩:=Zh.mp hP;have hiI:=Zb.mp hi;have hjI:=Zb.mp hj
   have hic:i*d< c:=lt_of_le_of_lt (Yc d (by omega:i≤ uMax)) huMax_c
   have hiA1:c-i*d∈A1:=Zb.mpr
    ⟨(hu_top_iff i hic).mpr (by omega),(hu_min_iff i hic).mpr (by omega)⟩
   exact Za.mpr ⟨Zh.mpr
    ⟨Zb.mpr ⟨by omega,by omega⟩,Zb.mpr ⟨by omega,by omega⟩⟩,by omega,hg,Or.inl hiA1⟩
  have hT12_disj:Disjoint T1 T2:=by rw[Zk];intro ⟨i,j⟩ h1 h2;have h1':=(Zb.mp (Zh.mp (Za.mp h1).1).2).2;have h2':=(Zb.mp (Zh.mp (Za.mp h2).1).2).1;omega
  have hcard_ge:T1.card+T2.card≤ E_L_hit.card:=by rw[hEL_eq,←Zq hT12_disj];exact Zm (Zu hT1_sub hT2_sub)
  have hT1_ge:=W5 Nd (u_min-1) W hNd1 hW_Nd;have hT2_ge:=Xt Nd (u_min-1) W u_end U_ab hNd1 hW_Nd hUab_Nd
  have hcardR:(T1.card:ℝ)+(T2.card:ℝ)≤(E_L_hit.card:ℝ):=by exact_mod_cast hcard_ge
  linarith
 have hPd_nat:Pd.card≤ Pd1_hit.card+Pd_v0.card+Pd_nc.card+Pd_ab.card:=by have h1:=(Zm hPd_cov).trans (Yh _ _);have h2:=Yh (Pd1_hit∪Pd_v0) Pd_nc;have h3:=Yh Pd1_hit Pd_v0;omega
 have hPd_R:(Pd.card:ℝ)≤(E_LR_hit.card:ℝ)+(Pd_v0.card:ℝ)+(Pd_nc.card:ℝ)+(Pd_ab.card:ℝ):=by rw[hELR_eq];exact_mod_cast hPd_nat
 have hPdv0_R:(Pd_v0.card:ℝ)≤(Nd:ℝ)+1:=by exact_mod_cast hPdv0_le
 have hPdab_R:(Pd_ab.card:ℝ)≤(U_ab:ℝ)*(V:ℝ):=by exact_mod_cast hPdab_le
 set scale:ℝ:=(N:ℝ)/(d:ℝ);have hsc_pos:0< scale:=div_pos hN_pos hd_pos;have hsc_sq:scale^2=(N:ℝ)^2/(d:ℝ)^2:=div_pow _ _ 2
 have hquad_bd:(U_ab:ℝ)*(V:ℝ)+(43/100:ℝ)*(W:ℝ)*(V:ℝ) -
   (285/1000:ℝ)*(W:ℝ)^2-(57/100:ℝ)*(W:ℝ)*(U_ab:ℝ) ≤
   max ((43/100*y)^2/(114/100)) (y-y^2-(57/100)*m1+(57/200)*m1^2)*scale^2 +3*scale:=by
  set w:ℝ:=(W:ℝ)/scale;set ua:ℝ:=(U_ab:ℝ)/scale;set v:ℝ:=(V:ℝ)/scale
  have hrew:(U_ab:ℝ)*(V:ℝ)+(43/100:ℝ)*(W:ℝ)*(V:ℝ) -
    (285/1000:ℝ)*(W:ℝ)^2-(57/100:ℝ)*(W:ℝ)*(U_ab:ℝ) =
    (ua*v+(43/100:ℝ)*w*v-(285/1000:ℝ)*w^2-(57/100:ℝ)*w*ua)*scale^2:=by
   dsimp only[w,ua,v];field_simp
  rw[hrew];have hw_nn:0≤ w:=div_nonneg (Nat.cast_nonneg _) hsc_pos.le;have hua_nn:0≤ ua:=div_nonneg (Nat.cast_nonneg _) hsc_pos.le;have hv_le:v≤ y:=(div_le_iff₀ hsc_pos).mpr hV_le
  have hy_le1:y≤1:=(div_le_one hN_pos).mpr (by exact_mod_cast (Nat.sub_le N c))
  have hm1_nn:0≤ m1:=div_nonneg (Nat.cast_nonneg _) hN_pos.le
  have hm1_le1:m1≤1:=(div_le_one hN_pos).mpr (by exact_mod_cast (by omega:R₁-L₁+1≤ N))
  have hw_le1:w≤1:=(div_le_one hsc_pos).mpr ((by exact_mod_cast (by omega:W≤ Nd):(W:ℝ)≤(Nd:ℝ)).trans hNd_le)
  refine Kb scale w ua v y m1 hsc_pos hw_nn hua_nn hv_le hy_le1 hm1_nn hm1_le1 hw_le1 ?_
  rcases Nat.eq_zero_or_pos U_ab with huab0|huab_pos
  ·left;dsimp only[ua];rw[huab0,Nat.cast_zero,zero_div]
  ·right
   have hu_end_eq:u_end=u_top:=by
    dsimp only[u_end]
    exact Yj (by dsimp only[U_ab,u_end] at huab_pos;omega)
   have hWd_ge:R₁-L₁+1≤(W+1)*d:=by
    have h1:(u_min-1)*d< c-R₁:=by
     have:u_min*d≤ c-R₁+d-1:=Nat.div_mul_le_self _ d
     have:u_min*d=(u_min-1)*d+d:=by
      have:=Nat.sub_add_cancel hu_min_pos;conv_lhs=>rw[←this];ring
     omega
    have h2:c-L₁<(u_top+1)*d:=by rw[mul_comm];exact Nat.lt_mul_div_succ (c-L₁) hd1
    have h3:(W+1)*d+(u_min-1)*d=(u_top+1)*d:=by rw[←Nat.add_mul];congr 1;omega
    omega
   have hW_lb:m1-1/scale≤ w:=by
    have h1R:((R₁-L₁+1:ℕ):ℝ)≤((W:ℝ)+1)*(d:ℝ):=by exact_mod_cast hWd_ge
    dsimp only[m1,w,scale];rw[one_div_div,div_div_eq_mul_div,←sub_div]
    exact div_le_div_of_nonneg_right (by linarith only[h1R]) hN_pos.le
   have hua_ub:ua+w≤1-y+1/scale:=by
    have h1:(W+U_ab-1)*d< c:=by
     have heq:W+U_ab-1=uMax-u_min:=by omega
     rw[heq]
     have:(uMax-u_min)*d≤ uMax*d:=Yc d (Nat.sub_le _ _)
     omega
    have h1R:((W:ℝ)+(U_ab:ℝ)-1)*(d:ℝ)≤(c:ℝ):=by
     have:((W+U_ab-1:ℕ):ℝ)*(d:ℝ)≤(c:ℝ):=by exact_mod_cast le_of_lt h1
     rw[Nat.cast_sub (by omega:1≤ W+U_ab),Nat.cast_add,Nat.cast_one] at this;exact this
    have hc_eq:(c:ℝ)/(N:ℝ)=1-y:=by dsimp only[y];rw[Nat.cast_sub hcN,sub_div,div_self hN_pos.ne'];ring
    dsimp only[ua,w,scale];rw[div_div_eq_mul_div,div_div_eq_mul_div,one_div_div];have h2:=div_le_div_of_nonneg_right h1R hN_pos.le
    have h3:((W:ℝ)+(U_ab:ℝ)-1)*(d:ℝ)/(N:ℝ) =(U_ab:ℝ)*(d:ℝ)/(N:ℝ)+(W:ℝ)*(d:ℝ)/(N:ℝ)-(d:ℝ)/(N:ℝ):=by ring
    linarith only[h2,h3,hc_eq]
   exact⟨hW_lb,hua_ub⟩
 have hNd_log:(Nd:ℝ)*(log (Nd:ℝ)+2)≤((N:ℝ)/(d:ℝ))*(log (N:ℝ)+2):=by
  calc (Nd:ℝ)*(log (Nd:ℝ)+2)
      ≤ (Nd:ℝ)*(log (N:ℝ)+2):=Zp (by linarith only[hlog_Nd]) (Nat.cast_nonneg _)
    _≤((N:ℝ)/(d:ℝ))*(log (N:ℝ)+2):=Zo hNd_le (by linarith only[hlog_nn])
 have hNd1R:(1:ℝ)≤(Nd:ℝ):=by exact_mod_cast hNd1
 rw[hsc_sq] at hquad_bd;dsimp only[scale] at hquad_bd
 have herr_N:(Nd:ℝ)+1+3*((N:ℝ)/(d:ℝ))≤5*((N:ℝ)/(d:ℝ))*(log (N:ℝ)+2):=by
  have hlog2:(2:ℝ)≤ log (N:ℝ)+2:=by linarith only[hlog_nn]
  nlinarith only[hNd_le,hNd1R,hlog2]
 have hlog_pos:0≤((N:ℝ)/(d:ℝ))*(log (N:ℝ)+2) :=mul_nonneg (div_nonneg hN_pos.le hd_pos.le) (by linarith only[hlog_nn])
 linarith only[hPd_R,hPdv0_R,hPdnc_le,hPdab_R,hEL_ge,hquad_bd,hNd_log,herr_N,hlog_pos]

end Szabo272
