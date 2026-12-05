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
public import Szabo272LicensedPart18

@[expose] public section
namespace Szabo272
open Finset Filter Asymptotics
open Real (log)
lemma Wx (N c:ℕ) (hN:1≤ N) (hc:c∈Icc 1 N)
  (P_c:Zf (Zf ℕ))
  (hPc_sub:∀ A∈P_c,A⊆Icc 1 N)
  (hPc:∀ A∈P_c,IsAP A/\2≤ A.card/\c∈A) :
  ∃ E_P:Zf (Zf ℕ),E_P⊆((Icc 1 N).erase c).powersetCard 2 ∧
   (∀ e∈E_P,∃ A∈P_c,e⊆A) ∧
   (∀ e∈E_P,∀ x y,e={x,y}->x≠y →
    ∃ A∈P_c,∃ a d k,2≤ k/\1≤ d/\(∀ z,z∈A↔∃ i< k,z=a+i*d) ∧
     Nat.gcd (max c x-min c x) (max c y-min c y)=d) ∧
   (P_c.card:ℝ)≤(E_P.card:ℝ)+200*(N:ℝ)*(log (N:ℝ)+2)^2:=by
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
  have hper_d:∀ d∈Icc 1 N,((Pd d).card:ℝ)≤((E_LR d).card:ℝ)+((E_L d).card:ℝ)+((E_R d).card:ℝ) +110*((N:ℝ)/(d:ℝ))*(log (N:ℝ)+2):=by
   intro d hd
   exact Vk N c d hN hc hd (Pd d) getU getV fun A hA=>by
    obtain⟨hAPc,hAd⟩:=Za.mp hA
    have:=hgetUV A hAPc;rwa[hAd] at this
  have h1:(P_c.card:ℝ)=∑ d∈Icc 1 N,((Pd d).card:ℝ):=by exact_mod_cast hPc_part
  have hEP_R:(((Icc 1 N).biUnion Ed).card:ℝ) =∑ d∈Icc 1 N,(((E_LR d).card:ℝ)+((E_L d).card:ℝ)+((E_R d).card:ℝ)):=by exact_mod_cast hEP_card
  have h2:∑ d∈Icc 1 N,((Pd d).card:ℝ) ≤(∑ d∈Icc 1 N,(((E_LR d).card:ℝ)+((E_L d).card:ℝ)+((E_R d).card:ℝ))) +∑ d∈Icc 1 N,(110*((N:ℝ)/(d:ℝ))*(log (N:ℝ)+2)):=by
   rw[←Finset.sum_add_distrib]
   exact Finset.sum_le_sum fun d hd=>by linarith[hper_d d hd]
  have h3:∑ d∈Icc 1 N,(110*((N:ℝ)/(d:ℝ))*(log (N:ℝ)+2)) =110*(N:ℝ)*(log (N:ℝ)+2)*∑ d∈Icc 1 N,(1:ℝ)/(d:ℝ):=by
   rw[Finset.mul_sum];refine Finset.sum_congr rfl fun d _=>?_;ring
  have hlog_nn:0≤ log (N:ℝ):=Real.log_nonneg (by exact_mod_cast hN)
  have h4:=Zp (Q0 N hN)
   (show (0:ℝ)≤110*(N:ℝ)*(log (N:ℝ)+2) by positivity)
  nlinarith

end Szabo272
