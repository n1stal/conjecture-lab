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
public import Szabo272LicensedPart06

@[expose] public section
namespace Szabo272
open Finset Filter Asymptotics
open Real (log)
lemma Vt (L m p:ℕ) (hp:p≤ L) :((((Icc 0 L) ×ˢ (Icc 0 L)).filter
   (fun z=>z.1≤ p/\p≤ z.2/\m≤ z.2-z.1+1)).card:ℝ) ≤
   fInt (L:ℝ) (m:ℝ)+4*(L:ℝ)+4:=by
 let S:=((Icc 0 L) ×ˢ (Icc 0 L)).filter
  (fun z=>z.1≤ p/\p≤ z.2/\m≤ z.2-z.1+1)
 let T1:=((Icc 0 p) ×ˢ (Icc 0 (L-p))).filter (fun z=>m≤ z.1+z.2)
 let T2:=((Icc 0 p) ×ˢ (Icc 0 (L-p))).filter (fun z=>z.1+z.2+1=m)
 have hmaps:Set.MapsTo (fun z:ℕ × ℕ=>(p-z.1,z.2-p)) (S:Set (ℕ × ℕ)) ((T1∪T2:Zf (ℕ × ℕ)):Set (ℕ × ℕ)):=by
  intro ⟨x,y⟩ hxy;obtain⟨hP,hx,hy,hlen⟩:=Za.mp (Zc.mp hxy);have hyL:=(Zb.mp (Zh.mp hP).2).2
  have hmemP:(p-x,y-p)∈(Icc 0 p) ×ˢ (Icc 0 (L-p)) :=Zh.mpr ⟨Zb.mpr ⟨Nat.zero_le _,by omega⟩,Zb.mpr ⟨Nat.zero_le _,by omega⟩⟩
  rw[Zc,Zd]
  rcases le_or_gt m ((p-x)+(y-p)) with hge|hlt
  ·exact Or.inl (Za.mpr ⟨hmemP,by dsimp;omega⟩)
  ·exact Or.inr (Za.mpr ⟨hmemP,by dsimp;omega⟩)
 have hinj:Set.InjOn (fun z:ℕ × ℕ=>(p-z.1,z.2-p)) (S:Set (ℕ × ℕ)):=by
  intro ⟨x₁,y₁⟩ h1 ⟨x₂,y₂⟩ h2 heq;have h1':=(Za.mp (Zc.mp h1)).2;have h2':=(Za.mp (Zc.mp h2)).2;have e1:p-x₁=p-x₂:=congrArg Prod.fst heq;have e2:y₁-p=y₂-p:=congrArg Prod.snd heq
  ext <;> dsimp <;> omega
 have hT2:T2.card≤ p+1:=by
  have hinj2:Set.InjOn Prod.fst (T2:Set (ℕ × ℕ)):=by
   intro ⟨x₁,y₁⟩ h1 ⟨x₂,y₂⟩ h2 heq;have e1:=(Za.mp (Zc.mp h1)).2;have e2:=(Za.mp (Zc.mp h2)).2
   dsimp at heq;ext <;> dsimp <;> omega
  have hmaps2:Set.MapsTo Prod.fst (T2:Set (ℕ × ℕ)) ((Icc 0 p:Zf ℕ):Set ℕ):=by intro z hz;exact Zc.mpr (Zh.mp (Za.mp (Zc.mp hz)).1).1
  exact (card_le_card_of_injOn _ hmaps2 hinj2).trans (by rw[Nat.card_Icc];omega)
 have hcard:S.card≤ T1.card+(L+1):=by have h1:=(card_le_card_of_injOn _ hmaps hinj).trans (Yh T1 T2);omega
 have hcardR:(S.card:ℝ)≤(T1.card:ℝ)+(L:ℝ)+1:=by exact_mod_cast hcard
 have hT1:=Xm p (L-p) m
 have hpq:p+(L-p)=L:=by omega
 rw[hpq] at hT1;linarith
lemma Ws (a b d m:ℕ) (hd:1≤ d) (hab:a≤ b)
  (F:Zf (Zf ℕ))
  (hsub:∀ A∈F,A⊆Icc a b)
  (hstep:∀ A∈F,∃ x₀ k,2≤ k/\m≤ k/\∀ x,x∈A↔∃ i< k,x=x₀+i*d)
  (hmeet:∀ A∈F,∀ B∈F,A≠B->(A∩B).Nonempty) :
  (F.card:ℝ)≤ fInt (((b-a:ℕ):ℝ)/(d:ℝ)) (m:ℝ)+4*(((b-a:ℕ):ℝ)/(d:ℝ))+4:=by
 rcases F.eq_empty_or_nonempty with rfl|hFne
 ·simp only[card_empty,Nat.cast_zero]
  have:=Vf (((b-a:ℕ):ℝ)/(d:ℝ)) (m:ℝ) (Nat.cast_nonneg m)
  positivity
 obtain⟨A₀,hA₀⟩:=hFne;obtain⟨x₀,k₀,hk₀,-,hA₀_eq⟩:=hstep A₀ hA₀
 have hmod_all:∀ A∈F,∀ x∈A,x % d=x₀ % d:=by
  intro A hA x hx;obtain⟨xA,kA,hkA,-,hA_eq⟩:=hstep A hA;obtain⟨ix,-,rfl⟩:=(hA_eq x).mp hx
  by_cases heq:A=A₀
  ·subst heq
   obtain⟨j,-,hj⟩:=(hA₀_eq (xA+ix*d)).mp hx;rw[hj,Nat.add_mul_mod_self_right]
  ·obtain⟨w,hw⟩:=hmeet A hA A₀ hA₀ heq
   obtain⟨iw,-,hwA⟩:=(hA_eq w).mp (Zn.mp hw).1;obtain⟨jw,-,hw₀⟩:=(hA₀_eq w).mp (Zn.mp hw).2
   have hm1:w % d=xA % d:=by rw[hwA,Nat.add_mul_mod_self_right]
   have hm2:w % d=x₀ % d:=by rw[hw₀,Nat.add_mul_mod_self_right]
   rw[Nat.add_mul_mod_self_right,←hm1,hm2]
 set L:=(b-a)/d
 have hlo:∀ A:Zf ℕ,∃ lo hi:ℕ,A∈F →
   lo∈A/\hi∈A/\(∀ x∈A,lo≤ x/\x≤ hi) ∧
   m≤(hi-a)/d-(lo-a)/d+1:=by
  intro A
  by_cases hA:A∈F
  ·obtain⟨xA,kA,hkA,hmA,hA_eq⟩:=hstep A hA
   have hmm:=Wa (by omega) (fun _=>hd) hA_eq
   have hxa:a≤ xA:=(Zb.mp (hsub A hA hmm.1)).1
   have hhi_sub:(xA+(kA-1)*d-a)/d=(xA-a)/d+(kA-1):=by
    have:xA+(kA-1)*d-a=(xA-a)+(kA-1)*d:=by omega
    rw[this,Nat.add_mul_div_right _ _ hd]
   exact⟨xA,xA+(kA-1)*d,fun _=>⟨hmm.1,hmm.2.1,hmm.2.2,by omega⟩⟩
  ·exact⟨0,0,fun h=>absurd h hA⟩
 choose lo hi hlh using hlo
 obtain⟨A_max,hA_max,hp_max⟩:=exists_max_image F (fun A=>(lo A-a)/d) ⟨A₀,hA₀⟩
 set p:=(lo A_max-a)/d
 have hp_le_L:p≤ L:=by
  have h1:=Zb.mp (hsub A_max hA_max (hlh A_max hA_max).1)
  exact Nat.div_le_div_right (by omega:lo A_max-a≤ b-a)
 let Box:=((Icc 0 L) ×ˢ (Icc 0 L)).filter
  (fun z=>z.1≤ p/\p≤ z.2/\m≤ z.2-z.1+1)
 have hmaps:Set.MapsTo (fun A=>((lo A-a)/d,(hi A-a)/d)) (F:Set (Zf ℕ)) (Box:Set (ℕ × ℕ)):=by
  intro A hA';have hA:=Zc.mp hA';obtain⟨hloA,hhiA,hbA,hmA⟩:=hlh A hA;have hloI:=Zb.mp (hsub A hA hloA);have hhiI:=Zb.mp (hsub A hA hhiA)
  have h1:(lo A-a)/d≤ L:=Nat.div_le_div_right (by omega)
  have h2:(hi A-a)/d≤ L:=Nat.div_le_div_right (by omega)
  have h3:(lo A-a)/d≤ p:=hp_max A hA
  have h4:p≤(hi A-a)/d:=by
   by_cases heq:A=A_max
   ·subst heq
    exact Nat.div_le_div_right (by have:=(hbA (hi A) hhiA).1;omega)
   ·obtain⟨w,hw⟩:=hmeet A hA A_max hA_max heq
    have hwA:=(hbA w (Zn.mp hw).1).2;have hwM:=((hlh A_max hA_max).2.2.1 w (Zn.mp hw).2).1
    exact Nat.div_le_div_right (by omega:lo A_max-a≤ hi A-a)
  exact Zc.mpr (Za.mpr ⟨Zh.mpr
   ⟨Zb.mpr ⟨Nat.zero_le _,h1⟩,Zb.mpr ⟨Nat.zero_le _,h2⟩⟩,h3,h4,hmA⟩)
 have hinj:Set.InjOn (fun A=>((lo A-a)/d,(hi A-a)/d)) (F:Set (Zf ℕ)):=by
  intro A hA' B hB' heq;have hA:=Zc.mp hA';have hB:=Zc.mp hB';obtain⟨hloA,hhiA,hbA,-⟩:=hlh A hA;obtain⟨hloB,hhiB,hbB,-⟩:=hlh B hB;have hq_lo:(lo A-a)/d=(lo B-a)/d:=congrArg Prod.fst heq;have hq_hi:(hi A-a)/d=(hi B-a)/d:=congrArg Prod.snd heq
  have hlo_eq:lo A=lo B:=by
   have h1:=(Zb.mp (hsub A hA hloA)).1;have h2:=(Zb.mp (hsub B hB hloB)).1;have hm1:lo A % d=lo B % d:=(hmod_all A hA _ hloA).trans (hmod_all B hB _ hloB).symm
   have hdm:(lo A-a) % d=(lo B-a) % d:=by
    rcases le_total (lo A) (lo B) with hle|hge
    ·have hdvd:d ∣ (lo B-a)-(lo A-a):=by
      have:(lo B-a)-(lo A-a)=lo B-lo A:=by omega
      rw[this];exact (Nat.modEq_iff_dvd' hle).mp hm1
     exact (Nat.modEq_iff_dvd' (by omega)).mpr hdvd
    ·have hdvd:d ∣ (lo A-a)-(lo B-a):=by
      have:(lo A-a)-(lo B-a)=lo A-lo B:=by omega
      rw[this];exact (Nat.modEq_iff_dvd' hge).mp hm1.symm
     exact ((Nat.modEq_iff_dvd' (by omega)).mpr hdvd).symm
   have e1:=Nat.div_add_mod (lo A-a) d;have e2:=Nat.div_add_mod (lo B-a) d;rw[hq_lo,hdm] at e1;omega
  have hhi_eq:hi A=hi B:=by
   have h1:=(Zb.mp (hsub A hA hhiA)).1;have h2:=(Zb.mp (hsub B hB hhiB)).1;have hm1:hi A % d=hi B % d:=(hmod_all A hA _ hhiA).trans (hmod_all B hB _ hhiB).symm
   have hdm:(hi A-a) % d=(hi B-a) % d:=by
    rcases le_total (hi A) (hi B) with hle|hge
    ·have hdvd:d ∣ (hi B-a)-(hi A-a):=by
      have:(hi B-a)-(hi A-a)=hi B-hi A:=by omega
      rw[this];exact (Nat.modEq_iff_dvd' hle).mp hm1
     exact (Nat.modEq_iff_dvd' (by omega)).mpr hdvd
    ·have hdvd:d ∣ (hi A-a)-(hi B-a):=by
      have:(hi A-a)-(hi B-a)=hi A-hi B:=by omega
      rw[this];exact (Nat.modEq_iff_dvd' hge).mp hm1.symm
     exact ((Nat.modEq_iff_dvd' (by omega)).mpr hdvd).symm
   have e1:=Nat.div_add_mod (hi A-a) d;have e2:=Nat.div_add_mod (hi B-a) d;rw[hq_hi,hdm] at e1;omega
  obtain⟨xA,kA,hkA,-,hA_eq⟩:=hstep A hA;obtain⟨xB,kB,hkB,-,hB_eq⟩:=hstep B hB
  have hmA:=Wa (by omega) (fun _=>hd) hA_eq
  have hmB:=Wa (by omega) (fun _=>hd) hB_eq
  have hxA:xA=lo A:=le_antisymm (hmA.2.2 _ hloA).1 (hbA _ hmA.1).1;have hxB:xB=lo B:=le_antisymm (hmB.2.2 _ hloB).1 (hbB _ hmB.1).1;have htopA:xA+(kA-1)*d=hi A:=le_antisymm (hbA _ hmA.2.1).2 (hmA.2.2 _ hhiA).2;have htopB:xB+(kB-1)*d=hi B:=le_antisymm (hbB _ hmB.2.1).2 (hmB.2.2 _ hhiB).2
  have hxAB:xA=xB:=by omega
  have hkAB:kA=kB:=by
   have:(kA-1)*d=(kB-1)*d:=by omega
   have:=Nat.eq_of_mul_eq_mul_right hd this
   omega
  ext x;rw[hA_eq,hB_eq,hxAB,hkAB]
 have hcardF:(F.card:ℝ)≤(Box.card:ℝ):=by exact_mod_cast card_le_card_of_injOn _ hmaps hinj
 have hBox:=Vt L m p hp_le_L;have hL_le:(L:ℝ)≤((b-a:ℕ):ℝ)/(d:ℝ):=Nat.cast_div_le;have hf_le:=Wf (Nat.cast_nonneg L) hL_le (Nat.cast_nonneg m);linarith
lemma Kh (N:ℕ) (F:Zf (Zf ℕ)) (hsub:∀ S∈F,S⊆Icc 1 N)
  (hsmall:∀ S∈F,S.card≤1):F.card≤ N+1:=by
 have hsubset:F⊆insert ∅ ((Icc 1 N).image (fun x=>({x}:Zf ℕ))):=by
  intro S hS
  rcases Nat.eq_zero_or_pos S.card with h0|hpos
  ·rw[card_eq_zero.mp h0];exact mem_insert_self _ _
  ·have h1:S.card=1:=by have:=hsmall S hS;omega
   obtain⟨x,hx⟩:=card_eq_one.mp h1
   refine mem_insert_of_mem (Zi.mpr ⟨x,?_,hx.symm⟩)
   exact hsub S hS (by rw[hx];exact mem_singleton_self x)
 calc F.card≤(insert ∅ ((Icc 1 N).image (fun x=>({x}:Zf ℕ)))).card :=
       Zm hsubset
   _≤((Icc 1 N).image (fun x=>({x}:Zf ℕ))).card+1:=card_insert_le _ _
   _≤(Icc 1 N).card+1:=Nat.add_le_add_right card_image_le 1
   _=N+1:=by rw[Nat.card_Icc];simp
lemma X9 (N:ℕ) (hN:1≤ N) (P:Zf (Zf ℕ))
  (hP:Zt N P)
  (hAP:∀ A∈P,IsAP A/\2≤ A.card) :
  (P.card:ℝ)≤(4125/10000:ℝ)*(N:ℝ)^2+12*(N:ℝ)*(log (N:ℝ)+2):=by
 have hsub:∀ A∈P,A⊆Icc 1 N:=fun A hA=>Zy.mp (hP.1 hA)
 have hmeet:∀ A∈P,∀ B∈P,A≠B->(A∩B).Nonempty:=by
  intro A hA B hB hAB;obtain⟨l,hl,hl'⟩:=hP.2 (Zc.mpr hA) (Zc.mpr hB) hAB;obtain⟨a,d,k,hk,-,hX⟩:=Qn (A∩B) l hl hl'
  exact⟨a,(hX a).mpr ⟨0,hk,by simp⟩⟩
 have hstep_ex:∀ A∈P,∃ d:ℕ,1≤ d/\d≤ N/\∃ x₀ k,2≤ k/\∀ x,x∈A↔∃ i< k,x=x₀+i*d:=by
  intro A hA;obtain⟨⟨a,d,k,hk,hdk,hX⟩,h2⟩:=hAP A hA
  have hk2:2≤ k:=by rwa[Qo hk hdk hX] at h2
  have hd1:1≤ d:=hdk (by omega)
  have hmm:=Wa hk hdk hX;have ha1:=Zb.mp (hsub A hA hmm.1);have hb1:=Zb.mp (hsub A hA hmm.2.1)
  have hdN:d≤ N:=by
   have:d≤(k-1)*d:=Nat.le_mul_of_pos_left d (by omega)
   omega
  exact⟨d,hd1,hdN,a,k,hk2,hX⟩
 let step:Zf ℕ->ℕ:=fun A=>if hA:A∈P then (hstep_ex A hA).choose else 0
 have hstep:∀ A∈P,1≤ step A/\step A≤ N/\∃ x₀ k,2≤ k/\∀ x,x∈A↔∃ i< k,x=x₀+i*step A:=by intro A hA;simpa [step,dif_pos hA] using (hstep_ex A hA).choose_spec
 have hpart:P.card=∑ d∈Icc 1 N,(P.filter (fun A=>step A=d)).card:=by
  rw[←card_biUnion]
  ·congr 1;ext A
   simp only[mem_biUnion,Zb,Za]
   constructor
   ·intro hA;obtain⟨h1,h2,-⟩:=hstep A hA;exact⟨step A,⟨h1,h2⟩,hA,rfl⟩
   ·rintro⟨_,_,hA,_⟩;exact hA
  ·intro d₁ _ d₂ _ hne
   simp only[Function.onFun];rw[Zk];intro A h1 h2;exact hne ((Za.mp h1).2.symm.trans (Za.mp h2).2)
 have hper_d:∀ d∈Icc 1 N,((P.filter (fun A=>step A=d)).card:ℝ) ≤(N:ℝ)^2/(4*(d:ℝ)^2)+4*(N:ℝ)/(d:ℝ)+4:=by
  intro d hd;have hd1:=(Zb.mp hd).1
  have hbd:=Ws 1 N d 0 hd1 hN (P.filter (fun A=>step A=d))
   (fun A hA=>hsub A (Za.mp hA).1)
   (fun A hA=>by
    obtain⟨hAP',heq⟩:=Za.mp hA;obtain⟨-,-,x₀,k,hk2,hX⟩:=hstep A hAP';rw[heq] at hX;exact⟨x₀,k,hk2,Nat.zero_le _,hX⟩)
   (fun A hA B hB hAB=>hmeet A (Za.mp hA).1 B (Za.mp hB).1 hAB)
  have hN1:(((N-1:ℕ):ℝ)/(d:ℝ))≤(N:ℝ)/(d:ℝ) :=div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1) (by positivity)
  have hf1:=Xr (((N-1:ℕ):ℝ)/(d:ℝ)) 0 (by positivity) le_rfl
  have hsq:(((N-1:ℕ):ℝ)/(d:ℝ))^2/4≤(N:ℝ)^2/(4*(d:ℝ)^2):=by
   have h1:(((N-1:ℕ):ℝ)/(d:ℝ))^2≤((N:ℝ)/(d:ℝ))^2 :=pow_le_pow_left₀ (by positivity) hN1 2
   have h2:((N:ℝ)/(d:ℝ))^2/4=(N:ℝ)^2/(4*(d:ℝ)^2):=by ring
   linarith
  have h4:4*((N:ℝ)/(d:ℝ))=4*(N:ℝ)/(d:ℝ):=by ring
  linarith
 have hsum_main:∑ d∈Icc 1 N,(N:ℝ)^2/(4*(d:ℝ)^2) ≤(4125/10000:ℝ)*(N:ℝ)^2:=by
  have hsub:Icc 1 N⊆({1,2}:Zf ℕ)∪Icc 3 N:=by intro d hd;simp only[Zb,Zd,Zx,Zj] at hd ⊢;omega
  have hdisj:Disjoint ({1,2}:Zf ℕ) (Icc 3 N):=by
   rw[Zk];intro d h1 h2;simp only[Zx,Zj] at h1
   have:=(Zb.mp h2).1;omega
  have hge3:=V0 N
  have h3N:∑ d∈Icc 3 N,(N:ℝ)^2/(4*(d:ℝ)^2) =(N:ℝ)^2*∑ d∈Icc 3 N,(1:ℝ)/(4*(d:ℝ)^2):=by
   rw[Finset.mul_sum];refine Finset.sum_congr rfl fun d _=>?_;ring
  calc ∑ d∈Icc 1 N,(N:ℝ)^2/(4*(d:ℝ)^2)
      ≤ ∑ d∈({1,2}:Zf ℕ)∪Icc 3 N,(N:ℝ)^2/(4*(d:ℝ)^2) :=sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)
    _=(∑ d∈({1,2}:Zf ℕ),(N:ℝ)^2/(4*(d:ℝ)^2)) +
          ∑ d∈Icc 3 N,(N:ℝ)^2/(4*(d:ℝ)^2):=Finset.sum_union hdisj
    _≤(4125/10000:ℝ)*(N:ℝ)^2:=by
        rw[sum_pair (by omega),h3N]
        nlinarith[sq_nonneg (N:ℝ)]
 have hsum_err1:∑ d∈Icc 1 N,4*(N:ℝ)/(d:ℝ)≤4*(N:ℝ)*(log (N:ℝ)+1):=by
  have heq:∑ d∈Icc 1 N,4*(N:ℝ)/(d:ℝ) =4*(N:ℝ)*∑ d∈Icc 1 N,(1:ℝ)/(d:ℝ):=by
   rw[Finset.mul_sum];refine Finset.sum_congr rfl fun d _=>?_;ring
  rw[heq]
  exact Zp (Q0 N hN) (by positivity)
 have hsum_err2:∑ _d∈Icc 1 N,(4:ℝ)=4*(N:ℝ):=by rw[Finset.sum_const,Nat.card_Icc,nsmul_eq_mul];simp;ring
 have hpartR:(P.card:ℝ)=∑ d∈Icc 1 N,((P.filter (fun A=>step A=d)).card:ℝ):=by exact_mod_cast hpart
 have hlog_nn:0≤ log (N:ℝ):=Real.log_nonneg (by exact_mod_cast hN)
 calc (P.card:ℝ)
     = ∑ d∈Icc 1 N,((P.filter (fun A=>step A=d)).card:ℝ):=hpartR
   _≤∑ d∈Icc 1 N,((N:ℝ)^2/(4*(d:ℝ)^2)+4*(N:ℝ)/(d:ℝ)+4) :=
       Finset.sum_le_sum hper_d
   _=(∑ d∈Icc 1 N,(N:ℝ)^2/(4*(d:ℝ)^2)) +
       (∑ d∈Icc 1 N,4*(N:ℝ)/(d:ℝ)) +
       ∑ _d∈Icc 1 N,(4:ℝ):=by
       rw[Finset.sum_add_distrib,Finset.sum_add_distrib]
   _≤(4125/10000:ℝ)*(N:ℝ)^2+12*(N:ℝ)*(log (N:ℝ)+2):=by
       nlinarith

end Szabo272
