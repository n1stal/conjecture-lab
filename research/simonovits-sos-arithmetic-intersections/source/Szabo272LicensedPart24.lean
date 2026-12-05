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
public import Szabo272LicensedPart23

@[expose] public section
namespace Szabo272
open Finset Filter Asymptotics
open Real (log)
lemma Vl (N c L₁ R₁:ℕ) (hN:1≤ N) (hc:c∈Icc 1 N)
  (hL1:1≤ L₁) (hLR1:L₁≤ R₁) (hR1c:R₁< c) (mod2:Bool)
  (P_c Q_c:Zf (Zf ℕ))
  (hF:Zt N (P_c∪Q_c))
  (hdisj:Disjoint P_c Q_c)
  (hPc:∀ A∈P_c,IsAP A/\2≤ A.card/\c∈A)
  (hPc_hit:∀ A∈P_c,(A∩Icc L₁ R₁).Nonempty)
  (hPc_odd:mod2=true->∀ A∈P_c,Odd (apStep A))
  (hQc:∀ S∈Q_c,¬ IsAP S/\c∈S) :
  let A1:=Icc L₁ R₁
  let m1:ℝ:=((R₁-L₁+1:ℕ):ℝ)/(N:ℝ)
  let y:ℝ:=((N-c:ℕ):ℝ)/(N:ℝ)
  let S_pc:ℝ:=if mod2 then 1235/1000 else 1645/1000
  ((Qa c A1 Q_c).card:ℝ)+(P_c.card:ℝ) ≤((m1-m1^2/2) +max ((43/100*y)^2/(114/100)) (y-y^2-(57/100)*m1+(57/200)*m1^2)*S_pc) *(N:ℝ)^2 +250*(N:ℝ)*(log (N:ℝ)+2)^2:=by
 classical
 intro A1 m1 y S_pc
 have hN_pos:(0:ℝ)<(N:ℝ):=by exact_mod_cast (by omega:0< N)
 have hcN:=(Zb.mp hc).2
 have hA1_sub:A1⊆(Icc 1 N).erase c:=fun x hx =>
  Zw.mpr ⟨by have:=(Zb.mp hx).2;omega,Zb.mpr ⟨by have:=(Zb.mp hx).1;omega,by have:=(Zb.mp hx).2;omega⟩⟩
 have hA1_card:A1.card=R₁-L₁+1:=by rw[Nat.card_Icc];omega
 have hQ_sub:Zt N Q_c :=⟨(Zs (s₁:=P_c)).trans hF.1,fun S hS T hT hST =>
   hF.2 (Zc.mpr (Zg _ (Zc.mp hS)))
    (Zc.mpr (Zg _ (Zc.mp hT))) hST⟩
 have hUV_ex:∀ A∈P_c,∃ u v:ℕ,u*apStep A< c/\c+v*apStep A≤ N ∧
   (∀ x,x∈A↔(∃ i≤ u,x=c-i*apStep A)\/(∃ j≤ v,x=c+j*apStep A)) :=
  fun A hA=>W0 (Zy.mp (hF.1 (Ze _ hA)))
   (hPc A hA).1 (hPc A hA).2.1 (hPc A hA).2.2
 let getU:Zf ℕ->ℕ:=fun A=>if hA:A∈P_c then (hUV_ex A hA).choose else 0
 let getV:Zf ℕ->ℕ:=fun A=>if hA:A∈P_c then (hUV_ex A hA).choose_spec.choose else 0
 have hUV:∀ A∈P_c,getU A*apStep A< c/\c+getV A*apStep A≤ N ∧
   (∀ x,x∈A↔(∃ i≤ getU A,x=c-i*apStep A)\/(∃ j≤ getV A,x=c+j*apStep A)):=by
  intro A hA;simpa only [getU,getV,dif_pos hA] using (hUV_ex A hA).choose_spec.choose_spec
 let Pd:ℕ->Zf (Zf ℕ):=fun d=>P_c.filter (fun A=>apStep A=d)
 let uMax:ℕ->ℕ:=fun d=>((Pd d).image getU).max.unbotD 0
 let Pd1_hit:ℕ->Zf (Zf ℕ):=fun d =>
  (Pd d).filter (fun A=>1≤ getU A/\1≤ getV A/\Nat.Coprime (getU A) (getV A)/\c-getU A*d∈A1)
 let E_LR_hit:ℕ->Zf (Zf ℕ):=fun d =>
  (Pd1_hit d).image (fun A=>({c-getU A*d,c+getV A*d}:Zf ℕ))
 let E_L_hit:ℕ->Zf (Zf ℕ):=fun d =>
  (((Icc 1 (uMax d)) ×ˢ (Icc 1 (uMax d))).filter
   (fun z=>z.1< z.2/\Nat.Coprime z.1 z.2/\(c-z.1*d∈A1\/c-z.2*d∈A1))).image
   (fun z=>({c-z.1*d,c-z.2*d}:Zf ℕ))
 let Ed:ℕ->Zf (Zf ℕ):=fun d=>E_LR_hit d∪E_L_hit d
 have huMax_ex:∀ d,1≤ uMax d->∃ A∈Pd d,getU A=uMax d:=by
  intro d hu
  rcases (Pd d).eq_empty_or_nonempty with hemp|hne
  ·exfalso;simp[uMax,hemp] at hu
  ·obtain⟨A,hA,hAmax⟩:=exists_max_image (Pd d) getU hne
   have hmax:((Pd d).image getU).max=(getU A:WithBot ℕ):=by
    refine le_antisymm ?_ (Finset.le_max (mem_image_of_mem getU hA))
    rw[Finset.max_le_iff];intro x hx;obtain⟨B,hB,rfl⟩:=Zi.mp hx;exact WithBot.coe_le_coe.mpr (hAmax B hB)
   exact⟨A,hA,by simp only[uMax,hmax];rfl⟩
 have hELR_prop:∀ d∈Icc 1 N,∀ e∈E_LR_hit d,e∈Qj N c A1/\(∃ A∈Pd d,e⊆A) ∧
   ∃ x y,e={x,y}/\x< c/\c< y/\Nat.gcd (c-x) (y-c)=d:=by
  intro d hd e he;have hd1:=(Zb.mp hd).1;obtain⟨A,hA1,rfl⟩:=Zi.mp he;obtain⟨hAPd,hu1,hv1,hcop,hA1m⟩:=Za.mp hA1;obtain⟨hAPc,hAd⟩:=Za.mp hAPd;obtain⟨huc,hvN,hAeq⟩:=hUV A hAPc;rw[hAd] at huc hvN hAeq
  have hlt1:c-getU A*d< c:=by have:=Nat.mul_pos hu1 hd1;omega
  have hlt2:c< c+getV A*d:=by have:=Nat.mul_pos hv1 hd1;omega
  have hsubA:({c-getU A*d,c+getV A*d}:Zf ℕ)⊆A:=by
   intro z hz;simp only[Zx,Zj] at hz
   rcases hz with rfl|rfl
   ·exact (hAeq _).mpr (Or.inl ⟨getU A,le_rfl,rfl⟩)
   ·exact (hAeq _).mpr (Or.inr ⟨getV A,le_rfl,rfl⟩)
  refine⟨Za.mpr ⟨Zz.mpr ⟨fun z hz=>Zw.mpr
   ⟨by simp only[Zx,Zj] at hz;rcases hz with rfl|rfl <;> omega,Zy.mp (hF.1 (Ze _ hAPc)) (hsubA hz)⟩,
   by rw[card_insert_of_notMem (Finset.notMem_singleton.mpr (by omega)),card_singleton]⟩,
   ⟨c-getU A*d,Zn.mpr ⟨by simp,hA1m⟩⟩⟩,
   ⟨A,hAPd,hsubA⟩,c-getU A*d,c+getV A*d,rfl,hlt1,hlt2,?_⟩
  have h1:c-(c-getU A*d)=getU A*d:=by omega
  have h2:c+getV A*d-c=getV A*d:=by omega
  rw[h1,h2,Nat.gcd_mul_right,hcop.gcd_eq_one,one_mul]
 have hEL_prop:∀ d∈Icc 1 N,∀ e∈E_L_hit d,e∈Qj N c A1/\(∃ A∈Pd d,e⊆A) ∧
   ∃ x y,e={x,y}/\x< c/\y< c/\x≠y/\Nat.gcd (c-x) (c-y)=d:=by
  intro d hd e he;have hd1:=(Zb.mp hd).1;obtain⟨⟨i,j⟩,hij,rfl⟩:=Zi.mp he;obtain⟨hijP,hiltj,hcop,hhitA1⟩:=Za.mp hij;dsimp only at hiltj hcop hhitA1 ⊢;obtain⟨hi,hj⟩:=Zh.mp hijP;dsimp only at hi hj;have hi1:=(Zb.mp hi).1;have hj_le:=(Zb.mp hj).2;have hi_le:=(Zb.mp hi).2
  obtain⟨A,hAPd,hAu⟩:=huMax_ex d (by omega)
  obtain⟨hAPc,hAd⟩:=Za.mp hAPd;obtain⟨huc,-,hAeq⟩:=hUV A hAPc;rw[hAd,hAu] at huc hAeq;have hi_lt:i*d< c:=lt_of_le_of_lt (Yc d hi_le) huc;have hj_lt:j*d< c:=lt_of_le_of_lt (Yc d hj_le) huc
  have hlt1:c-i*d< c:=by have:=Nat.mul_pos hi1 hd1;omega
  have hlt2:c-j*d< c:=by have:=Nat.mul_pos (by omega:0< j) hd1;omega
  have hne:c-i*d≠c-j*d:=by have:=Nat.mul_lt_mul_of_pos_right hiltj hd1;omega
  have hsubA:({c-i*d,c-j*d}:Zf ℕ)⊆A:=by
   intro z hz;simp only[Zx,Zj] at hz
   rcases hz with rfl|rfl
   ·exact (hAeq _).mpr (Or.inl ⟨i,hi_le,rfl⟩)
   ·exact (hAeq _).mpr (Or.inl ⟨j,hj_le,rfl⟩)
  refine⟨Za.mpr ⟨Zz.mpr ⟨fun z hz=>Zw.mpr
   ⟨by simp only[Zx,Zj] at hz;rcases hz with rfl|rfl <;> omega,Zy.mp (hF.1 (Ze _ hAPc)) (hsubA hz)⟩,
   by rw[card_insert_of_notMem (Finset.notMem_singleton.mpr hne),card_singleton]⟩,
   hhitA1.elim (fun h1=>⟨c-i*d,Zn.mpr ⟨by simp,h1⟩⟩)
    (fun h2=>⟨c-j*d,Zn.mpr ⟨by simp,h2⟩⟩)⟩,
   ⟨A,hAPd,hsubA⟩,c-i*d,c-j*d,rfl,hlt1,hlt2,hne,?_⟩
  have h1:c-(c-i*d)=i*d:=by omega
  have h2:c-(c-j*d)=j*d:=by omega
  rw[h1,h2,Nat.gcd_mul_right,hcop.gcd_eq_one,one_mul]
 have hEd_card:∀ d∈Icc 1 N,(Ed d).card=(E_LR_hit d).card+(E_L_hit d).card:=by
  intro d hd
  refine Zq ?_
  rw[Zk];intro e h1 h2;obtain⟨-,-,x₁,y₁,he1,-,hy1,-⟩:=hELR_prop d hd e h1;obtain⟨-,-,x₂,y₂,he2,hx2,hy2,-⟩:=hEL_prop d hd e h2
  have:y₁∈({x₂,y₂}:Zf ℕ):=by rw[←he2,he1];simp
  simp only[Zx,Zj] at this;omega
 have hEd_disj:Set.PairwiseDisjoint ((Icc 1 N):Set ℕ) Ed:=by
  intro d₁ hd₁ d₂ hd₂ hne;simp only[Function.onFun];rw[Zk];intro e he1 he2
  have hgcd:∀ d∈Icc 1 N,e∈Ed d →
    ∀ x y,e={x,y}->x≠y->Nat.gcd (max c x-min c x) (max c y-min c y)=d:=by
   intro d hd he x y hxy _
   rcases Zd.mp he with h1|h2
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
  have he_mem:e∈Qj N c A1:=by
   rcases Zd.mp he1 with h1|h2
   ·exact (hELR_prop d₁ (Zc.mp hd₁) e h1).1
   ·exact (hEL_prop d₁ (Zc.mp hd₁) e h2).1
  obtain⟨x,y,hnexy,hxy⟩:=card_eq_two.mp (Zz.mp (Za.mp he_mem).1).2
  exact hne ((hgcd d₁ (Zc.mp hd₁) he1 x y hxy hnexy).symm.trans
   (hgcd d₂ (Zc.mp hd₂) he2 x y hxy hnexy))
 set Dset:Zf ℕ:=if mod2 then (Icc 1 N).filter Odd else Icc 1 N
 have hDset_sub:Dset⊆Icc 1 N:=by dsimp only[Dset];split_ifs;exact Zl _ _;exact Subset.rfl
 let Forbid:=Dset.biUnion Ed
 have hF_sub:Forbid⊆Qj N c A1:=by
  refine biUnion_subset.mpr fun d hd e he=>?_
  rcases Zd.mp he with h1|h2
  ·exact (hELR_prop d (hDset_sub hd) e h1).1
  ·exact (hEL_prop d (hDset_sub hd) e h2).1
 have hF_disj:∀ S∈Q_c,Disjoint (Qs c S) Forbid:=by
  intro S hSQ;rw[Zk];intro e heS heF;obtain⟨d,hd,heEd⟩:=mem_biUnion.mp heF
  have hexA:∃ A∈Pd d,e⊆A:=by
   rcases Zd.mp heEd with h1|h2
   ·exact (hELR_prop d (hDset_sub hd) e h1).2.1
   ·exact (hEL_prop d (hDset_sub hd) e h2).2.1
  obtain⟨A,hAPd,hsubA⟩:=hexA;have hAPc:=(Za.mp hAPd).1
  have hSA:S≠A:=fun h=>Zk.mp hdisj hAPc (h ▸ hSQ)
  exact Qt hF (Zg _ hSQ) (Ze _ hAPc)
   hSA (hPc A hAPc).2.2 heS hsubA
 have hpack:=Qq (P:=A1) hQ_sub (fun S hS=>(hQc S hS).2) hF_sub hF_disj
 have hForb_card:Forbid.card=∑ d∈Dset,((E_LR_hit d).card+(E_L_hit d).card):=by
  rw[card_biUnion (hEd_disj.subset (Finset.coe_subset.mpr hDset_sub))]
  exact Finset.sum_congr rfl fun d hd=>hEd_card d (hDset_sub hd)
 have hPc_part:P_c.card=∑ d∈Dset,(Pd d).card:=by
  rw[←card_biUnion]
  ·congr 1;ext A;simp only[Pd,mem_biUnion,Za]
   constructor
   ·intro hA
    have hsp:=Qg (Zy.mp (hF.1 (Ze _ hA))) (hPc A hA).1 (hPc A hA).2.1
    refine⟨apStep A,?_,hA,rfl⟩
    dsimp only[Dset];split_ifs with hm
    ·exact Za.mpr ⟨Zb.mpr ⟨hsp.1,hsp.2.1⟩,hPc_odd hm A hA⟩
    ·exact Zb.mpr ⟨hsp.1,hsp.2.1⟩
   ·rintro⟨_,_,hA,_⟩;exact hA
  ·intro d₁ _ d₂ _ hne;simp only[Function.onFun];rw[Zk]
   intro A h1 h2;exact hne ((Za.mp h1).2.symm.trans (Za.mp h2).2)
 set Qcoef:ℝ:=max ((43/100*y)^2/(114/100)) (y-y^2-(57/100)*m1+(57/200)*m1^2)
 have hQcoef_nn:0≤ Qcoef:=le_trans (by positivity) (Ym _ _)
 have hsum_inv:∑ d∈Dset,(1:ℝ)/(d:ℝ)^2≤ S_pc:=by
  dsimp only[Dset,S_pc];split_ifs
  ·exact Xa N
  ·exact W3 N
 have hsum_harm:∑ d∈Dset,(1:ℝ)/(d:ℝ)≤ log (N:ℝ)+1 :=(sum_le_sum_of_subset_of_nonneg hDset_sub (fun _ _ _=>by positivity)).trans (Q0 N hN)
 have hsum_Pc:(P_c.card:ℝ)≤(Forbid.card:ℝ)+Qcoef*S_pc*(N:ℝ)^2 +190*(N:ℝ)*(log (N:ℝ)+2)*(log (N:ℝ)+1):=by
  have h1:(P_c.card:ℝ)=∑ d∈Dset,((Pd d).card:ℝ):=by exact_mod_cast hPc_part
  have h2:(Forbid.card:ℝ)=∑ d∈Dset,(((E_LR_hit d).card:ℝ)+((E_L_hit d).card:ℝ)):=by exact_mod_cast hForb_card
  rw[h1,h2]
  have hper:∀ d∈Dset,((Pd d).card:ℝ)≤(((E_LR_hit d).card:ℝ)+((E_L_hit d).card:ℝ)) +Qcoef*(N:ℝ)^2*((1:ℝ)/(d:ℝ)^2) +190*(N:ℝ)*(log (N:ℝ)+2)*((1:ℝ)/(d:ℝ)):=by
   intro d hd
   have h:=Xy N c L₁ R₁ d hN hc hL1 hLR1 hR1c (hDset_sub hd) (Pd d) getU getV
    (fun A hA=>by obtain⟨hAPc,hAd⟩:=Za.mp hA;have:=hUV A hAPc;rwa[hAd] at this)
    (fun A hA=>hPc_hit A (Za.mp hA).1)
   have h':((Pd d).card:ℝ)≤((E_LR_hit d).card:ℝ)+((E_L_hit d).card:ℝ) +Qcoef*((N:ℝ)^2/(d:ℝ)^2)+190*((N:ℝ)/(d:ℝ))*(log (N:ℝ)+2):=h
   have heq1:Qcoef*((N:ℝ)^2/(d:ℝ)^2)=Qcoef*(N:ℝ)^2*((1:ℝ)/(d:ℝ)^2):=by ring
   have heq2:190*((N:ℝ)/(d:ℝ))*(log (N:ℝ)+2) =190*(N:ℝ)*(log (N:ℝ)+2)*((1:ℝ)/(d:ℝ)):=by ring
   linarith
  have hlog_nn:0≤ log (N:ℝ):=Real.log_nonneg (by exact_mod_cast hN)
  calc ∑ d∈Dset,((Pd d).card:ℝ)
      ≤ ∑ d∈Dset,((((E_LR_hit d).card:ℝ)+((E_L_hit d).card:ℝ)) +Qcoef*(N:ℝ)^2*((1:ℝ)/(d:ℝ)^2) +190*(N:ℝ)*(log (N:ℝ)+2)*((1:ℝ)/(d:ℝ))):=Finset.sum_le_sum hper
    _=(∑ d∈Dset,(((E_LR_hit d).card:ℝ)+((E_L_hit d).card:ℝ))) +
        Qcoef*(N:ℝ)^2*(∑ d∈Dset,(1:ℝ)/(d:ℝ)^2) +
        190*(N:ℝ)*(log (N:ℝ)+2)*(∑ d∈Dset,(1:ℝ)/(d:ℝ)):=by
        simp only[Finset.sum_add_distrib,←Finset.mul_sum]
    _≤(∑ d∈Dset,(((E_LR_hit d).card:ℝ)+((E_L_hit d).card:ℝ))) +
        Qcoef*(N:ℝ)^2*S_pc +
        190*(N:ℝ)*(log (N:ℝ)+2)*(log (N:ℝ)+1):=by
        have ha:=Zp hsum_inv (by positivity:0≤ Qcoef*(N:ℝ)^2)
        have hb:=Zp hsum_harm (by positivity:0≤190*(N:ℝ)*(log (N:ℝ)+2))
        linarith
    _=(∑ d∈Dset,(((E_LR_hit d).card:ℝ)+((E_L_hit d).card:ℝ))) +
        Qcoef*S_pc*(N:ℝ)^2 +
        190*(N:ℝ)*(log (N:ℝ)+2)*(log (N:ℝ)+1):=by ring
 have hhit_R:((Qa c A1 Q_c).card:ℝ)+(Forbid.card:ℝ)≤(m1-m1^2/2)*(N:ℝ)^2:=by
  have h1:((Qa c A1 Q_c).card:ℝ)+(Forbid.card:ℝ)≤((Qj N c A1).card:ℝ):=by exact_mod_cast hpack
  have h2:=Wc N c hc A1 hA1_sub;rw[hA1_card] at h2
  have h3:((R₁-L₁+1:ℕ):ℝ)*(N:ℝ)-((R₁-L₁+1:ℕ):ℝ)^2/2 =(m1-m1^2/2)*(N:ℝ)^2:=by dsimp only[m1];field_simp
  linarith
 have hlog_nn:0≤ log (N:ℝ):=Real.log_nonneg (by exact_mod_cast hN)
 nlinarith

end Szabo272
