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
public import Szabo272LicensedPart12

@[expose] public section
namespace Szabo272
open Finset Filter Asymptotics
open Real (log)
lemma Kd (N k s q₀:ℕ) (hN:1≤ N) (hq₀:1≤ q₀) (hk:4*q₀+4≤ k)
  (Q_near:Zf (Zf ℕ)) (hQ:Zt N Q_near)
  (hsize:∀ S∈Q_near,k≤ S.card/\S.card≤ s)
  (hnear:∀ S∈Q_near,1≤ S.card-Qc S/\S.card-Qc S≤ q₀) :
  (Q_near.card:ℝ) ≤8*((q₀:ℝ)+1)*(N:ℝ)^2*(log (N:ℝ)+1)/(k:ℝ) +16*((q₀:ℝ)+1+(s:ℝ))*(N:ℝ)^2/(k:ℝ)^2:=by
 set D:=2*N/k
 have hP_ex:∀ S∈Q_near,∃ (P:Zf ℕ) (a d:ℕ),P⊆S/\P.card=Qc S/\1≤ d/\d≤ D ∧
   (∀ x,x∈P↔∃ i< Qc S,x=a+i*d) ∧
   (∀ A⊆S,IsAP A->A.card≤ Qc S):=by
  intro S hS;have hSz:=hsize S hS;have hNr:=hnear S hS
  obtain⟨P,hPS,⟨a,d,l,hl,hdl,hPeq⟩,hPcard,hPmax⟩:=Wo S (card_pos.mp (by omega))
  have hl_eq:l=Qc S:=by rw[←Qo hl hdl hPeq,hPcard]
  subst hl_eq
  have hd1:1≤ d:=hdl (by omega)
  have hsubS:S⊆Icc 1 N:=Zy.mp (hQ.1 hS);have hmm:=Wa hl hdl hPeq;have ha1:=(Zb.mp (hsubS (hPS hmm.1))).1;have hbN:=(Zb.mp (hsubS (hPS hmm.2.1))).2
  have hkd:k*d≤2*N:=by
   have h1:(Qc S-1)*d≤ N:=by omega
   have h2:k≤2*(Qc S-1):=by omega
   calc k*d≤(2*(Qc S-1))*d:=Yc d h2
     _=2*((Qc S-1)*d):=by ring
     _≤2*N:=Yd 2 h1
  have hdD:d≤ D:=(Nat.le_div_iff_mul_le (by omega:0< k)).mpr (by rw[mul_comm];exact hkd)
  exact⟨P,a,d,hPS,hPcard,hd1,hdD,hPeq,hPmax⟩
 let getP:Zf ℕ->Zf ℕ:=fun S=>if hS:S∈Q_near then (hP_ex S hS).choose else ∅
 let getA:Zf ℕ->ℕ:=fun S=>if hS:S∈Q_near then (hP_ex S hS).choose_spec.choose else 0
 let getD:Zf ℕ->ℕ:=fun S=>if hS:S∈Q_near then (hP_ex S hS).choose_spec.choose_spec.choose else 0
 have hget:∀ S∈Q_near,getP S⊆S/\(getP S).card=Qc S/\1≤ getD S/\getD S≤ D ∧
   (∀ x,x∈getP S↔∃ i< Qc S,x=getA S+i*getD S) ∧
   (∀ A⊆S,IsAP A->A.card≤ Qc S):=by
  intro S hS;simpa only [getP,getA,getD,dif_pos hS] using (hP_ex S hS).choose_spec.choose_spec.choose_spec
 have hclean_triples:∀ S∈Q_near,∀ w∈S \ getP S,k/2≤((Qb S).filter (fun t=>∃ x∈getP S,t={w,x,x+getD S})).card:=by
  intro S hS w hw;obtain⟨hPS,hPcard,hd1,-,hPeq,hPmax⟩:=hget S hS;have hSz:=hsize S hS;have hNr:=hnear S hS;set p:=Qc S;set a:=getA S;set d:=getD S;set R:=S \ getP S
  have hRcard:R.card≤ q₀:=by have h1:R.card+(getP S).card=S.card:=Yb hPS;omega
  obtain⟨hwS,hwP⟩:=Ye.mp hw
  set Clean:=(range (p-1)).filter (fun i =>
   ∀ u∈R,¬ (a+i*d< u/\u< a+(i+1)*d))
  have hClean_ge:k/2≤ Clean.card:=by
   set Dirty:=(range (p-1)).filter (fun i =>
    ∃ u∈R,a+i*d< u/\u< a+(i+1)*d)
   have hDirty_le:Dirty.card≤ R.card:=by
    have hch:∀ i∈Dirty,∃ u∈R,a+i*d< u/\u< a+(i+1)*d:=fun i hi=>(Za.mp hi).2
    let fu:ℕ->ℕ:=fun i=>if hi:i∈Dirty then (hch i hi).choose else 0
    have hfu:∀ i∈Dirty,fu i∈R/\a+i*d< fu i/\fu i< a+(i+1)*d:=by intro i hi;simpa [fu,dif_pos hi] using (hch i hi).choose_spec
    refine card_le_card_of_injOn fu (fun i hi=>Zc.mpr (hfu i (Zc.mp hi)).1) ?_
    intro i₁ hi₁ i₂ hi₂ heq;have h1:=hfu i₁ (Zc.mp hi₁);have h2:=hfu i₂ (Zc.mp hi₂);rw[heq] at h1
    have hlt1:i₁< i₂+1:=Nat.lt_of_mul_lt_mul_right (by omega:i₁*d<(i₂+1)*d)
    have hlt2:i₂< i₁+1:=Nat.lt_of_mul_lt_mul_right (by omega:i₂*d<(i₁+1)*d)
    omega
   have heqD:(range (p-1)).filter (fun i=>¬ ∀ u∈R,¬ (a+i*d< u/\u< a+(i+1)*d))=Dirty:=by ext i;simp only[Dirty,Za,not_forall,not_not,exists_prop]
   have hpart:Clean.card+Dirty.card=p-1:=by
    have h0:=card_filter_add_card_filter_not (s:=range (p-1))
     (p:=fun i=>∀ u∈R,¬ (a+i*d< u/\u< a+(i+1)*d))
    rw[heqD,card_range] at h0;exact h0
   omega
  have hmaps:Set.MapsTo (fun i=>({w,a+i*d,a+i*d+d}:Zf ℕ))
    (Clean:Set ℕ) (((Qb S).filter (fun t=>∃ x∈getP S,t={w,x,x+d})):Set (Zf ℕ)):=by
   intro i hi;obtain⟨hiR,hcl⟩:=Za.mp (Zc.mp hi);have hilt:i< p-1:=mem_range.mp hiR
   have hxP:a+i*d∈getP S:=(hPeq _).mpr ⟨i,by omega,rfl⟩
   have hx1P:a+i*d+d∈getP S:=(hPeq _).mpr ⟨i+1,by omega,by ring⟩
   have hadj:∀ u∈S,¬ (min (a+i*d) (a+i*d+d)< u/\u< max (a+i*d) (a+i*d+d)):=by
    intro u huS hbtw;rw[Yl (Nat.le_add_right _ _),Yi (Nat.le_add_right _ _)] at hbtw
    by_cases huP:u∈getP S
    ·obtain⟨j,-,rfl⟩:=(hPeq u).mp huP
     have h1:i*d< j*d:=by omega
     have h2:j*d<(i+1)*d:=by
      have hmul:(i+1)*d=i*d+d:=by ring
      omega
     have:=Nat.lt_of_mul_lt_mul_right h1
     have:=Nat.lt_of_mul_lt_mul_right h2
     omega
    ·have huR:u∈R:=Ye.mpr ⟨huS,huP⟩
     have:=hcl u huR
     have hmul:a+(i+1)*d=a+i*d+d:=by ring
     rw[hmul] at this;exact this hbtw
   have hw_not_run:w∉Qf S (a+i*d) d:=by
    intro hwrun;have hPsubR:getP S⊆Qf S (a+i*d) d:=Qv hPS hd1 hPeq hxP
    have hgt:p+1≤(Qf S (a+i*d) d).card:=by have h1:=Zm (insert_subset_iff.mpr ⟨hwrun,hPsubR⟩);rw[card_insert_of_notMem hwP,hPcard] at h1;exact h1
    have hle:=hPmax _ (Qz _ _ _) (Wh hd1 (hPS hxP));omega
   have hbad:Qk S {a+i*d,a+i*d+d,w}:=by
    have h:=Wp (hPS hxP) (hPS hx1P) hwS (by omega) hadj
    rw[Yl (Nat.le_add_right _ _),Yi (Nat.le_add_right _ _)] at h
    have hsub:a+i*d+d-(a+i*d)=d:=by omega
    rw[hsub] at h;exact h hw_not_run
   have heqset:({w,a+i*d,a+i*d+d}:Zf ℕ)={a+i*d,a+i*d+d,w}:=by ext z;simp;tauto
   rw[Zc,Za];dsimp only;exact⟨(Qh S _).mpr (heqset ▸ hbad),a+i*d,hxP,rfl⟩
  have hinj:Set.InjOn (fun i=>({w,a+i*d,a+i*d+d}:Zf ℕ)) (Clean:Set ℕ):=by
   intro i₁ h1 i₂ h2 heq;have hi1:=mem_range.mp (Za.mp (Zc.mp h1)).1;have hi2:=mem_range.mp (Za.mp (Zc.mp h2)).1
   have hnw1:w∉({a+i₁*d,a+i₁*d+d}:Zf ℕ):=by
    simp only[Zx,Zj,not_or]
    exact⟨fun h=>hwP (h ▸ (hPeq _).mpr ⟨i₁,by omega,rfl⟩),fun h=>hwP (h ▸ (hPeq _).mpr ⟨i₁+1,by omega,by ring⟩)⟩
   have hnw2:w∉({a+i₂*d,a+i₂*d+d}:Zf ℕ):=by
    simp only[Zx,Zj,not_or]
    exact⟨fun h=>hwP (h ▸ (hPeq _).mpr ⟨i₂,by omega,rfl⟩),fun h=>hwP (h ▸ (hPeq _).mpr ⟨i₂+1,by omega,by ring⟩)⟩
   have herase:({a+i₁*d,a+i₁*d+d}:Zf ℕ)={a+i₂*d,a+i₂*d+d}:=by
    have:=congrArg (fun s=>erase s w) heq
    simpa [erase_insert hnw1,erase_insert hnw2] using this
   have h1m:a+i₁*d∈({a+i₂*d,a+i₂*d+d}:Zf ℕ):=by rw[←herase];simp
   have h2m:a+i₂*d∈({a+i₁*d,a+i₁*d+d}:Zf ℕ):=by rw[herase];simp
   simp only[Zx,Zj] at h1m h2m
   exact Nat.eq_of_mul_eq_mul_right hd1 (by omega)
  exact hClean_ge.trans (card_le_card_of_injOn _ hmaps hinj)
 have hpart:Q_near.card=∑ d∈Icc 1 D,(Q_near.filter (fun S=>getD S=d)).card:=by
  rw[←card_biUnion]
  ·congr 1;ext S
   simp only[mem_biUnion,Zb,Za]
   constructor
   ·intro hS;obtain⟨-,-,h1,h2,-⟩:=hget S hS;exact⟨getD S,⟨h1,h2⟩,hS,rfl⟩
   ·rintro⟨_,_,hS,_⟩;exact hS
  ·intro d₁ _ d₂ _ hne
   simp only[Function.onFun];rw[Zk];intro S h1 h2;exact hne ((Za.mp h1).2.symm.trans (Za.mp h2).2)
 have hper_d:∀ d∈Icc 1 D,(Q_near.filter (fun S=>getD S=d)).card*(k/2) ≤(q₀+1)*N*(N/d+1)+s*N:=by
  intro d hd;have hd1:=(Zb.mp hd).1
  set Gd:=Q_near.filter (fun S=>getD S=d)
  rcases Gd.eq_empty_or_nonempty with hGd0|⟨S₀,hS₀⟩
  ·rw[hGd0,card_empty,zero_mul];exact Nat.zero_le _
  have hS₀Q:=(Za.mp hS₀).1;have hS₀d:=(Za.mp hS₀).2;obtain⟨hP₀S,hP₀card,-,-,hP₀eq,-⟩:=hget S₀ hS₀Q;set Res:=insert (getA S₀ % d) ((S₀ \ getP S₀).image (· % d))
  have hRes_card:Res.card≤ q₀+1:=by
   have h1:(S₀ \ getP S₀).card+(getP S₀).card=S₀.card:=Yb hP₀S;have h2:=(hnear S₀ hS₀Q).2
   calc Res.card≤((S₀ \ getP S₀).image (· % d)).card+1:=card_insert_le _ _
     _≤(S₀ \ getP S₀).card+1:=Nat.add_le_add_right card_image_le 1
     _≤ q₀+1:=by omega
  set Gd1:=Gd.filter (fun S=>getA S % d∈Res)
  set Gd2:=Gd.filter (fun S=>¬ (getA S % d∈Res))
  have hGpart:Gd.card=Gd1.card+Gd2.card :=(card_filter_add_card_filter_not (s:=Gd) (p:=fun S=>getA S % d∈Res)).symm
  have hGd1:Gd1.card*(k/2)≤(q₀+1)*N*(N/d+1):=by
   let W:Zf ℕ->ℕ:=fun S =>
    if hS:S∈Gd1 then
     have hSQ:=(Za.mp (Za.mp hS).1).1
     have hne:(S \ getP S).Nonempty:=by
      have h1:(S \ getP S).card+(getP S).card=S.card:=Yb (hget S hSQ).1
      have:=(hnear S hSQ).1;have:=(hget S hSQ).2.1
      exact card_pos.mp (by omega)
     hne.choose
    else 0
   let B1:Zf ℕ->Zf (Zf ℕ):=fun S =>
    (Qb S).filter (fun t=>∃ x∈getP S,t={W S,x,x+d})
   have hdisj1:Set.PairwiseDisjoint (Gd1:Set (Zf ℕ)) B1:=by
    intro S hS T hT hST;simp only[Function.onFun];rw[Zk];intro t htS htT;have hSQ:=(Za.mp (Za.mp (Zc.mp hS)).1).1;have hTQ:=(Za.mp (Za.mp (Zc.mp hT)).1).1
    exact We hQ hSQ hTQ hST
     ((Qh S t).mp (Za.mp htS).1)
     ((Qh T t).mp (Za.mp htT).1).2.1
   let Pool1:=((Icc 1 N) ×ˢ ((Icc 1 N).filter (fun x=>x % d∈Res))).image
    (fun z=>({z.1,z.2,z.2+d}:Zf ℕ))
   have hsub1:Gd1.biUnion B1⊆Pool1:=by
    intro t ht;obtain⟨S,hS,htB⟩:=mem_biUnion.mp ht;have hSGd:=(Za.mp hS).1;have hSres:=(Za.mp hS).2;have hSQ:=(Za.mp hSGd).1;have hSd:=(Za.mp hSGd).2;obtain⟨x,hxP,rfl⟩:=(Za.mp htB).2
    have hWmem:W S∈S \ getP S:=by simp only[W,dif_pos hS];exact Exists.choose_spec _
    have hsubS:S⊆Icc 1 N:=Zy.mp (hQ.1 hSQ);have hWI:W S∈Icc 1 N:=hsubS (Ye.mp hWmem).1;have hxI:x∈Icc 1 N:=hsubS ((hget S hSQ).1 hxP)
    have hxmod:x % d∈Res:=by obtain⟨i,-,rfl⟩:=((hget S hSQ).2.2.2.2.1 x).mp hxP;rw[hSd,Nat.add_mul_mod_self_right];exact hSres
    exact Zi.mpr ⟨(W S,x),Zh.mpr ⟨hWI,Za.mpr ⟨hxI,hxmod⟩⟩,rfl⟩
   have hPool1_card:Pool1.card≤(q₀+1)*N*(N/d+1):=by
    have hfilt:((Icc 1 N).filter (fun x=>x % d∈Res)).card≤ Res.card*(N/d+1):=by
     have hsubR:(Icc 1 N).filter (fun x=>x % d∈Res) ⊆
       Res.biUnion (fun r=>(Icc 1 N).filter (fun x=>x % d=r)):=by
      intro x hx;obtain⟨hxI,hxr⟩:=Za.mp hx;exact mem_biUnion.mpr ⟨x % d,hxr,Za.mpr ⟨hxI,rfl⟩⟩
     calc ((Icc 1 N).filter (fun x=>x % d∈Res)).card
         ≤ (Res.biUnion (fun r=>(Icc 1 N).filter (fun x=>x % d=r))).card:=Zm hsubR
       _≤∑ r∈Res,((Icc 1 N).filter (fun x=>x % d=r)).card:=card_biUnion_le
       _≤∑ _r∈Res,(N/d+1):=by
           refine Finset.sum_le_sum fun r _=>?_
           have hinj:Set.InjOn (fun x=>x/d) (((Icc 1 N).filter (fun x=>x % d=r)):Set ℕ):=by intro x hx y hy hxy;dsimp only at hxy;have m1:=(Za.mp (Zc.mp hx)).2;have m2:=(Za.mp (Zc.mp hy)).2;have e1:=Nat.div_add_mod x d;have e2:=Nat.div_add_mod y d;rw[hxy,m1,←m2] at e1;omega
           have hmaps:Set.MapsTo (fun x=>x/d) (((Icc 1 N).filter (fun x=>x % d=r)):Set ℕ)
               ((range (N/d+1):Zf ℕ):Set ℕ):=by
             intro x hx;have hxN:=(Zb.mp (Za.mp (Zc.mp hx)).1).2;exact Zc.mpr (mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hxN)))
           exact (card_le_card_of_injOn _ hmaps hinj).trans (by rw[card_range])
       _=Res.card*(N/d+1):=by rw[Finset.sum_const,smul_eq_mul]
    calc Pool1.card≤((Icc 1 N) ×ˢ ((Icc 1 N).filter (fun x=>x % d∈Res))).card:=card_image_le
      _=N*((Icc 1 N).filter (fun x=>x % d∈Res)).card:=by rw[card_product,Nat.card_Icc];simp
      _≤ N*(Res.card*(N/d+1)):=Yd N hfilt
      _=Res.card*N*(N/d+1):=by ring
      _≤(q₀+1)*N*(N/d+1):=Yc _ (Yc N hRes_card)
   calc Gd1.card*(k/2)=∑ _S∈Gd1,(k/2):=by rw[Finset.sum_const,smul_eq_mul]
     _≤∑ S∈Gd1,(B1 S).card:=by
         refine Finset.sum_le_sum fun S hS=>?_
         have hSGd:=(Za.mp hS).1;have hSQ:=(Za.mp hSGd).1;have hSd:=(Za.mp hSGd).2
         have hWmem:W S∈S \ getP S:=by simp only[W,dif_pos hS];exact Exists.choose_spec _
         simpa only [B1,hSd] using hclean_triples S hSQ (W S) hWmem
     _=(Gd1.biUnion B1).card:=(card_biUnion hdisj1).symm
     _≤ Pool1.card:=Zm hsub1
     _≤(q₀+1)*N*(N/d+1):=hPool1_card
  have hGd2:Gd2.card*(k/2)≤ s*N:=by
   have hW2_ex:∀ S∈Gd2,∃ w∈S \ getP S,w∈S₀:=by
    intro S hS;have hSGd:=(Za.mp hS).1;have hSnotRes:=(Za.mp hS).2;have hSQ:=(Za.mp hSGd).1;have hSd:=(Za.mp hSGd).2
    have hneS₀:S≠S₀:=fun h=>hSnotRes (by subst h;exact mem_insert_self _ _)
    obtain⟨l,hl,hl'⟩:=hQ.2 (Zc.mpr hSQ) (Zc.mpr hS₀Q) hneS₀;obtain⟨aI,dI,kI,hkI,-,hIeq⟩:=Qn (S∩S₀) l hl hl'
    have hmemI:aI∈S∩S₀:=(hIeq aI).mpr ⟨0,hkI,by simp⟩
    obtain⟨hS_in,hS₀_in⟩:=Zn.mp hmemI
    have hnotP:aI∉getP S:=by
     intro hP_in;obtain⟨i,-,hi⟩:=((hget S hSQ).2.2.2.2.1 aI).mp hP_in
     have hmodA:aI % d=getA S % d:=by rw[hi,hSd,Nat.add_mul_mod_self_right]
     apply hSnotRes;rw[←hmodA]
     by_cases hP₀_in:aI∈getP S₀
     ·obtain⟨j,-,hj⟩:=(hP₀eq aI).mp hP₀_in
      rw[hj,hS₀d,Nat.add_mul_mod_self_right];exact mem_insert_self _ _
     ·exact mem_insert_of_mem (mem_image_of_mem _ (Ye.mpr ⟨hS₀_in,hP₀_in⟩))
    exact⟨aI,Ye.mpr ⟨hS_in,hnotP⟩,hS₀_in⟩
   let W2:Zf ℕ->ℕ:=fun S=>if hS:S∈Gd2 then (hW2_ex S hS).choose else 0
   let B2:Zf ℕ->Zf (Zf ℕ):=fun S =>
    (Qb S).filter (fun t=>∃ x∈getP S,t={W2 S,x,x+d})
   have hdisj2:Set.PairwiseDisjoint (Gd2:Set (Zf ℕ)) B2:=by
    intro S hS T hT hST;simp only[Function.onFun];rw[Zk];intro t htS htT;have hSQ:=(Za.mp (Za.mp (Zc.mp hS)).1).1;have hTQ:=(Za.mp (Za.mp (Zc.mp hT)).1).1
    exact We hQ hSQ hTQ hST
     ((Qh S t).mp (Za.mp htS).1)
     ((Qh T t).mp (Za.mp htT).1).2.1
   let Pool2:=(S₀ ×ˢ Icc 1 N).image (fun z=>({z.1,z.2,z.2+d}:Zf ℕ))
   have hsub2:Gd2.biUnion B2⊆Pool2:=by
    intro t ht;obtain⟨S,hS,htB⟩:=mem_biUnion.mp ht;have hSQ:=(Za.mp (Za.mp hS).1).1;obtain⟨x,hxP,rfl⟩:=(Za.mp htB).2
    have hW2spec:W2 S∈S \ getP S/\W2 S∈S₀:=by simpa only [W2,dif_pos hS] using (hW2_ex S hS).choose_spec
    have hxI:x∈Icc 1 N:=Zy.mp (hQ.1 hSQ) ((hget S hSQ).1 hxP);exact Zi.mpr ⟨(W2 S,x),Zh.mpr ⟨hW2spec.2,hxI⟩,rfl⟩
   have hPool2_card:Pool2.card≤ s*N:=by
    calc Pool2.card≤(S₀ ×ˢ Icc 1 N).card:=card_image_le
      _=S₀.card*N:=by rw[card_product,Nat.card_Icc];simp
      _≤ s*N:=Yc N (hsize S₀ hS₀Q).2
   calc Gd2.card*(k/2)=∑ _S∈Gd2,(k/2):=by rw[Finset.sum_const,smul_eq_mul]
     _≤∑ S∈Gd2,(B2 S).card:=by
         refine Finset.sum_le_sum fun S hS=>?_
         have hSGd:=(Za.mp hS).1;have hSQ:=(Za.mp hSGd).1;have hSd:=(Za.mp hSGd).2
         have hW2mem:W2 S∈S \ getP S:=by simpa only [W2,dif_pos hS] using (hW2_ex S hS).choose_spec.1
         simpa only [B2,hSd] using hclean_triples S hSQ (W2 S) hW2mem
     _=(Gd2.biUnion B2).card:=(card_biUnion hdisj2).symm
     _≤ Pool2.card:=Zm hsub2
     _≤ s*N:=hPool2_card
  rw[hGpart,add_mul];exact Nat.add_le_add hGd1 hGd2
 have hsum_nat:Q_near.card*(k/2) ≤∑ d∈Icc 1 D,((q₀+1)*N*(N/d+1)+s*N):=by rw[hpart,Finset.sum_mul];exact Finset.sum_le_sum hper_d
 have hsum_R:(Q_near.card:ℝ)*((k/2:ℕ):ℝ) ≤((q₀:ℝ)+1)*(N:ℝ)^2*(log (N:ℝ)+1) +((q₀:ℝ)+1+(s:ℝ))*(N:ℝ)*(D:ℝ):=by
  have hcast:(Q_near.card:ℝ)*((k/2:ℕ):ℝ) ≤∑ d∈Icc 1 D,(((q₀:ℝ)+1)*(N:ℝ)*((N:ℝ)/(d:ℝ)+1)+(s:ℝ)*(N:ℝ)):=by
   calc (Q_near.card:ℝ)*((k/2:ℕ):ℝ)
       ≤ ∑ d∈Icc 1 D,((((q₀+1)*N*(N/d+1)+s*N:ℕ):ℝ)):=by exact_mod_cast hsum_nat
     _≤∑ d∈Icc 1 D,(((q₀:ℝ)+1)*(N:ℝ)*((N:ℝ)/(d:ℝ)+1)+(s:ℝ)*(N:ℝ)):=by
         refine Finset.sum_le_sum fun d _=>?_
         push_cast;have hdiv:((N/d:ℕ):ℝ)≤(N:ℝ)/(d:ℝ):=Nat.cast_div_le
         have hqN:(0:ℝ)≤((q₀:ℝ)+1)*(N:ℝ):=by positivity
         nlinarith
  have hDN:D≤ N:=by
   have:2*N/k≤2*N/4:=Nat.div_le_div_left (by omega) (by omega)
   omega
  have hharm:∑ d∈Icc 1 D,(1:ℝ)/(d:ℝ)≤ log (N:ℝ)+1:=by
   refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _=>by positivity)).trans (Q0 N hN)
   intro d hd;simp only[Zb] at hd ⊢;omega
  have hrew:∑ d∈Icc 1 D,(((q₀:ℝ)+1)*(N:ℝ)*((N:ℝ)/(d:ℝ)+1)+(s:ℝ)*(N:ℝ)) =((q₀:ℝ)+1)*(N:ℝ)^2*(∑ d∈Icc 1 D,(1:ℝ)/(d:ℝ)) +((q₀:ℝ)+1+(s:ℝ))*(N:ℝ)*(D:ℝ):=by
   have h1:∀ d∈Icc 1 D,((q₀:ℝ)+1)*(N:ℝ)*((N:ℝ)/(d:ℝ)+1)+(s:ℝ)*(N:ℝ) =((q₀:ℝ)+1)*(N:ℝ)^2*((1:ℝ)/(d:ℝ))+((q₀:ℝ)+1+(s:ℝ))*(N:ℝ):=by intro d _;ring
   rw[Finset.sum_congr rfl h1,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Nat.card_Icc,nsmul_eq_mul];simp only[Nat.add_sub_cancel];ring
  rw[hrew] at hcast
  have hnn:0≤((q₀:ℝ)+1)*(N:ℝ)^2:=by positivity
  nlinarith
 have hk_half:(k:ℝ)≤4*((k/2:ℕ):ℝ):=by exact_mod_cast (by omega:k≤4*(k/2))
 have hD_le:(D:ℝ)≤2*(N:ℝ)/(k:ℝ):=by
  have:((2*N/k:ℕ):ℝ)≤((2*N:ℕ):ℝ)/(k:ℝ):=Nat.cast_div_le
  push_cast at this;exact this
 have hk_pos:(0:ℝ)<(k:ℝ):=by exact_mod_cast (by omega:0< k)
 have hmul:(Q_near.card:ℝ)*(k:ℝ)^2 ≤8*((q₀:ℝ)+1)*(N:ℝ)^2*(log (N:ℝ)+1)*(k:ℝ) +16*((q₀:ℝ)+1+(s:ℝ))*(N:ℝ)^2:=by
  have hD_k:(D:ℝ)*(k:ℝ)≤2*(N:ℝ):=by
   have:=(le_div_iff₀ hk_pos).mp hD_le;linarith
  have h1:(Q_near.card:ℝ)*(k:ℝ)≤4*(((q₀:ℝ)+1)*(N:ℝ)^2*(log (N:ℝ)+1) +((q₀:ℝ)+1+(s:ℝ))*(N:ℝ)*(D:ℝ)):=by nlinarith[Nat.cast_nonneg (α:=ℝ) Q_near.card]
  have h2:(Q_near.card:ℝ)*(k:ℝ)^2 ≤4*((q₀:ℝ)+1)*(N:ℝ)^2*(log (N:ℝ)+1)*(k:ℝ) +4*((q₀:ℝ)+1+(s:ℝ))*(N:ℝ)*((D:ℝ)*(k:ℝ)):=by have hm:=Zo h1 hk_pos.le;linarith
  have h3:4*((q₀:ℝ)+1+(s:ℝ))*(N:ℝ)*((D:ℝ)*(k:ℝ)) ≤8*((q₀:ℝ)+1+(s:ℝ))*(N:ℝ)^2:=by
   have h3a:=Zp hD_k (show (0:ℝ)≤4*((q₀:ℝ)+1+(s:ℝ))*(N:ℝ) by positivity)
   have h3b:4*((q₀:ℝ)+1+(s:ℝ))*(N:ℝ)*(2*(N:ℝ)) =8*((q₀:ℝ)+1+(s:ℝ))*(N:ℝ)^2:=by ring
   linarith
  have h4:(0:ℝ)≤4*((q₀:ℝ)+1)*(N:ℝ)^2*(log (N:ℝ)+1)*(k:ℝ):=by
   have hlog_nn:0≤ log (N:ℝ):=Real.log_nonneg (by exact_mod_cast hN)
   positivity
  have h5:(0:ℝ)≤8*((q₀:ℝ)+1+(s:ℝ))*(N:ℝ)^2:=by positivity
  linarith
 have hgoal:(Q_near.card:ℝ)*(k:ℝ)^2 ≤(8*((q₀:ℝ)+1)*(N:ℝ)^2*(log (N:ℝ)+1)/(k:ℝ) +16*((q₀:ℝ)+1+(s:ℝ))*(N:ℝ)^2/(k:ℝ)^2)*(k:ℝ)^2:=by
  have hrw:(8*((q₀:ℝ)+1)*(N:ℝ)^2*(log (N:ℝ)+1)/(k:ℝ) +16*((q₀:ℝ)+1+(s:ℝ))*(N:ℝ)^2/(k:ℝ)^2)*(k:ℝ)^2 =8*((q₀:ℝ)+1)*(N:ℝ)^2*(log (N:ℝ)+1)*(k:ℝ) +16*((q₀:ℝ)+1+(s:ℝ))*(N:ℝ)^2:=by field_simp
  rw[hrw];exact hmul
 exact le_of_mul_le_mul_right hgoal (by positivity:(0:ℝ)<(k:ℝ)^2)

end Szabo272
