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
public import Szabo272LicensedPart07

@[expose] public section
namespace Szabo272
open Finset Filter Asymptotics
open Real (log)
noncomputable def Qb (S:Zf ℕ):Zf (Zf ℕ) :=letI:=Classical.propDecidable
 (S.powersetCard 3).filter (fun t=>∀ A∈S.powerset,IsAP A->¬ (t⊆A))
lemma Qh (S t:Zf ℕ):t∈Qb S↔Qk S t:=by
 classical
 unfold Qb Qk;simp only[Za,Zz,Zy]
 constructor
 ·rintro⟨⟨hsub,hcard⟩,hno⟩
  exact⟨hcard,hsub,fun A hAP hAS=>hno A hAS hAP⟩
 ·rintro⟨hcard,hsub,hno⟩
  exact⟨⟨hsub,hcard⟩,fun A hAS hAP=>hno A hAP hAS⟩
noncomputable def Qc (S:Zf ℕ):ℕ :=letI:=Classical.propDecidable
 ((S.powerset.filter IsAP).image card).max.unbotD 0
lemma Wo (S:Zf ℕ) (hne:S.Nonempty) :∃ P⊆S,IsAP P/\P.card=Qc S/\∀ A⊆S,IsAP A->A.card≤ Qc S:=by
 classical
 let APs:=S.powerset.filter IsAP
 have hAPne:APs.Nonempty:=by
  obtain⟨x,hx⟩:=hne
  exact⟨{x},Za.mpr ⟨Zy.mpr (singleton_subset_iff.mpr hx),W4 ⟨x,mem_singleton_self x⟩ (by simp)⟩⟩
 obtain⟨P,hP,hPmax⟩:=exists_max_image APs card hAPne
 have hmax_eq:(APs.image card).max=(P.card:WithBot ℕ):=by
  refine le_antisymm ?_ ?_
  ·rw[Finset.max_le_iff]
   intro c hc;obtain⟨A,hA,rfl⟩:=Zi.mp hc;exact WithBot.coe_le_coe.mpr (hPmax A hA)
  ·exact Finset.le_max (mem_image_of_mem card hP)
 have hdef:Qc S=P.card:=by
  have h1:WithBot.unbotD 0 (APs.image card).max=P.card:=by rw[hmax_eq];rfl
  rw[←h1];unfold Qc;congr 2;ext x;simp[APs]
 obtain⟨hPsub,hPAP⟩:=Za.mp hP
 refine⟨P,Zy.mp hPsub,hPAP,hdef.symm,fun A hAS hAAP=>?_⟩
 rw[hdef];exact hPmax A (Za.mpr ⟨Zy.mpr hAS,hAAP⟩)
lemma Vu (S:Zf ℕ) (h2:2≤ S.card) :(S.card-1)*(S.card-Qc S)≤2*(Qb S).card:=by
 set m:=S.card;set p:=Qc S
 let e:Fin m ↪o ℕ:=S.orderEmbOfFin rfl
 have he_mem:∀ i:Fin m,e i∈S:=fun i=>orderEmbOfFin_mem S rfl i
 have he_adj:∀ i:Fin (m-1),∀ w∈S,¬ (min (e ⟨i.1,by omega⟩) (e ⟨i.1+1,by omega⟩)< w ∧
    w< max (e ⟨i.1,by omega⟩) (e ⟨i.1+1,by omega⟩)):=by
  intro i w hw hbtw
  have hlt:e ⟨i.1,by omega⟩< e ⟨i.1+1,by omega⟩:=e.strictMono (by simp[Fin.lt_def])
  rw[Yl hlt.le,Yi hlt.le] at hbtw
  obtain⟨j,hj⟩:∃ j:Fin m,e j=w:=by
   have:w∈Set.range e:=by rw[range_orderEmbOfFin];exact hw
   exact this
  rw[←hj] at hbtw
  have h1:(⟨i.1,by omega⟩:Fin m)< j:=e.lt_iff_lt.mp hbtw.1
  have h2':j<(⟨i.1+1,by omega⟩:Fin m):=e.lt_iff_lt.mp hbtw.2
  simp only[Fin.lt_def] at h1 h2';omega
 let Pairs:=(univ:Zf (Fin (m-1))).biUnion (fun i =>
  let z:=e ⟨i.1,by omega⟩
  let u:=e ⟨i.1+1,by omega⟩
  (S \ Qf S z (u-z)).image (fun v=>(i,({z,u,v}:Zf ℕ))))
 have hPairs_ge:(m-1)*(m-p)≤ Pairs.card:=by
  rw[card_biUnion]
  ·calc (m-1)*(m-p)=∑ _i:Fin (m-1),(m-p):=by
          rw[Finset.sum_const,card_fin,smul_eq_mul]
      _≤∑ i:Fin (m-1),
            ((S \ Qf S (e ⟨i.1,by omega⟩) (e ⟨i.1+1,by omega⟩-e ⟨i.1,by omega⟩)).image
              (fun v=>(i,({e ⟨i.1,by omega⟩,e ⟨i.1+1,by omega⟩,v}:Zf ℕ)))).card:=by
          refine Finset.sum_le_sum fun i _=>?_
          set z:=e ⟨i.1,by omega⟩
          set u:=e ⟨i.1+1,by omega⟩
          have hzS:z∈S:=he_mem ⟨i.1,by omega⟩
          have huS:u∈S:=he_mem ⟨i.1+1,by omega⟩
          have hlt:z< u:=e.strictMono (by simp[Fin.lt_def])
          have hR_ap:IsAP (Qf S z (u-z)):=Wh (by omega) hzS
          have hR_le:(Qf S z (u-z)).card≤ p:=by obtain⟨-,-,-,-,hmax⟩:=Wo S ⟨z,hzS⟩;exact hmax _ (Qz S z (u-z)) hR_ap
          have hsdiff:(S \ Qf S z (u-z)).card≥m-p:=by have h1:=Yb (Qz S z (u-z));omega
          rw[card_image_of_injOn]
          · exact hsdiff
          · intro v₁ hv₁ v₂ hv₂ hpair
            have heqt:({z,u,v₁}:Zf ℕ)={z,u,v₂}:=congrArg Prod.snd hpair;have hv₁_not:v₁∉Qf S z (u-z):=(Ye.mp (Zc.mp hv₁)).2;have hv₂_not:v₂∉Qf S z (u-z):=(Ye.mp (Zc.mp hv₂)).2
            have hne_z1:v₁≠z:=fun h=>hv₁_not (h ▸ Q4 hzS _)
            have hne_u1:v₁≠u:=by
              intro h;subst h;have hbad:=Wp hzS huS huS (ne_of_lt hlt) (he_adj i);rw[Yl hlt.le,Yi hlt.le] at hbad;have hc:=(hbad hv₁_not).1
              have:({z,u,u}:Zf ℕ)={z,u}:=by ext x;simp
              rw[this] at hc
              have:({z,u}:Zf ℕ).card≤2:=(card_insert_le _ _).trans (by simp)
              omega
            have hv1_in:v₁∈({z,u,v₂}:Zf ℕ):=by rw[←heqt];simp
            simp only[Zx,Zj] at hv1_in
            rcases hv1_in with rfl|rfl|rfl
            · exact absurd rfl hne_z1
            · exact absurd rfl hne_u1
            · rfl
  ·intro i₁ _ i₂ _ hne
   simp only[Function.onFun];rw[Zk];intro p hp1 hp2;obtain⟨_,_,rfl⟩:=Zi.mp hp1;obtain⟨_,_,hpair⟩:=Zi.mp hp2;exact hne (congrArg Prod.fst hpair).symm
 have hPairs_le:Pairs.card≤2*(Qb S).card:=by
  have hsubP:Pairs⊆(Qb S).biUnion (fun t =>
    ((univ:Zf (Fin (m-1))).filter
     (fun i=>e ⟨i.1,by omega⟩∈t/\e ⟨i.1+1,by omega⟩∈t)).image (fun i=>(i,t))):=by
   intro ⟨i,t⟩ hit;obtain⟨j,-,ht⟩:=mem_biUnion.mp hit;obtain⟨v,hv,hpair⟩:=Zi.mp ht
   rcases Prod.mk.inj hpair with ⟨rfl,rfl⟩
   set z:=e ⟨j.1,by omega⟩
   set u:=e ⟨j.1+1,by omega⟩
   have hlt:z< u:=e.strictMono (by simp[Fin.lt_def])
   obtain⟨hvS,hvR⟩:=Ye.mp hv
   have hbad:Qk S {z,u,v}:=by
    have h:=Wp (he_mem ⟨j.1,by omega⟩) (he_mem ⟨j.1+1,by omega⟩)
     hvS (ne_of_lt hlt) (he_adj j)
    rw[Yl hlt.le,Yi hlt.le] at h;exact h hvR
   refine mem_biUnion.mpr ⟨{z,u,v},(Qh S _).mpr hbad,Zi.mpr ⟨j,Za.mpr ⟨mem_univ _,by simp[z],by simp[u]⟩,rfl⟩⟩
  calc Pairs.card≤((Qb S).biUnion (fun t =>
          ((univ:Zf (Fin (m-1))).filter
            (fun i=>e ⟨i.1,by omega⟩∈t/\e ⟨i.1+1,by omega⟩∈t)).image (fun i=>(i,t)))).card :=
        Zm hsubP
    _≤∑ t∈Qb S,(((univ:Zf (Fin (m-1))).filter
          (fun i=>e ⟨i.1,by omega⟩∈t/\e ⟨i.1+1,by omega⟩∈t)).image (fun i=>(i,t))).card :=
        card_biUnion_le
    _≤∑ t∈Qb S,2:=by
        refine Finset.sum_le_sum fun t ht=>?_
        refine card_image_le.trans ?_
        have ht3:t.card=3:=((Qh S t).mp ht).1
        let I:=(univ:Zf (Fin (m-1))).filter
          (fun i=>e ⟨i.1,by omega⟩∈t/\e ⟨i.1+1,by omega⟩∈t)
        have hne_t:t.Nonempty:=card_pos.mp (by omega)
        have hmaps:Set.MapsTo (fun i:Fin (m-1)=>e ⟨i.1,by omega⟩)
            (I:Set (Fin (m-1))) ((t.erase (t.max' hne_t)):Set ℕ):=by
          intro i hi;obtain⟨-,h1,h2⟩:=Za.mp (Zc.mp hi)
          have hlt:e ⟨i.1,by omega⟩< e ⟨i.1+1,by omega⟩:=e.strictMono (by simp[Fin.lt_def])
          have hle:e ⟨i.1+1,by omega⟩≤ t.max' hne_t:=le_max' t _ h2
          dsimp only
          exact Zc.mpr (Zw.mpr ⟨by omega,h1⟩)
        have hinj:Set.InjOn (fun i:Fin (m-1)=>e ⟨i.1,by omega⟩) (I:Set (Fin (m-1))):=by
          intro i _ j _ heq;have hfin:=e.injective heq;exact Fin.ext (congrArg (Fin.val:Fin m->ℕ) hfin)
        calc I.card≤(t.erase (t.max' hne_t)).card:=card_le_card_of_injOn _ hmaps hinj
          _=2:=by rw[card_erase_of_mem (max'_mem t hne_t),ht3]
    _=2*(Qb S).card:=by rw[Finset.sum_const,smul_eq_mul,mul_comm]
 omega
lemma Xf (A:Zf ℕ) :2*((A ×ˢ A).filter (fun z=>z.1< z.2)).card=A.card*(A.card-1):=by
 set S1:=(A ×ˢ A).filter (fun z=>z.1< z.2)
 set S2:=(A ×ˢ A).filter (fun z=>z.2< z.1)
 have heq':S2.card=S1.card:=by
  refine card_bij (fun z _=>(z.2,z.1)) ?_ ?_ ?_
  ·intro z hz;obtain⟨hP',hlt⟩:=Za.mp hz
   obtain⟨hx,hy⟩:=Zh.mp hP';exact Za.mpr ⟨Zh.mpr ⟨hy,hx⟩,hlt⟩
  ·intro z _ w _ h;ext <;> [exact congrArg Prod.snd h;exact congrArg Prod.fst h]
  ·intro z hz;obtain⟨hP',hlt⟩:=Za.mp hz
   obtain⟨hx,hy⟩:=Zh.mp hP';exact⟨(z.2,z.1),Za.mpr ⟨Zh.mpr ⟨hy,hx⟩,hlt⟩,rfl⟩
 have hdisj:Disjoint S1 S2:=by
  rw[Zk];intro z h1 h2
  have:=(Za.mp h1).2;have:=(Za.mp h2).2;omega
 have hunion:S1∪S2=(A ×ˢ A).filter (fun z=>¬ (z.1=z.2)):=by
  ext z;simp only[S1,S2,Zd,Za];constructor
  ·rintro (⟨h1,h2⟩|⟨h1,h2⟩) <;> exact⟨h1,by omega⟩
  ·rintro⟨h1,h2⟩;rcases lt_or_gt_of_ne h2 with h|h
   ·exact Or.inl ⟨h1,h⟩
   ·exact Or.inr ⟨h1,h⟩
 have hdiag:((A ×ˢ A).filter (fun z=>z.1=z.2)).card=A.card:=by
  refine card_bij (fun z _=>z.1) ?_ ?_ ?_
  ·intro z hz;exact (Zh.mp (Za.mp hz).1).1
  ·intro z hz w hw hzw
   have e1:=(Za.mp hz).2;have e2:=(Za.mp hw).2
   ext <;> omega
  ·intro x hx;exact⟨(x,x),Za.mpr ⟨Zh.mpr ⟨hx,hx⟩,rfl⟩,rfl⟩
 have hpart:=card_filter_add_card_filter_not (s:=A ×ˢ A) (p:=fun z=>z.1=z.2)
 rw[hdiag,card_product,←hunion,Zq hdisj,heq'] at hpart
 have hmul:A.card*(A.card-1)+A.card=A.card*A.card:=by
  rcases Nat.eq_zero_or_pos A.card with h0|hpos
  ·simp[h0]
  ·obtain⟨t,ht⟩:∃ t,A.card=t+1:=⟨A.card-1,by omega⟩
   rw[ht];simp only[Nat.add_sub_cancel];ring
 omega

end Szabo272
