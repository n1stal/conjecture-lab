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
public import Szabo272LicensedPart10

@[expose] public section
namespace Szabo272
open Finset Filter Asymptotics
open Real (log)
lemma Xu (S:Zf ℕ) (hm:5100≤ S.card)
  (hq1:1≤ S.card-Qc S) (hq2:100*(S.card-Qc S)< S.card) :
  (S.card-Qc S)*S.card^2≤100*(Qb S).card:=by
 set m:=S.card;set p:=Qc S;set q:=m-p
 obtain⟨P,hPS,⟨a,d,k,hk,hdk,hPeq⟩,hPcard,hPmax⟩:=Wo S (card_pos.mp (by omega))
 have hk_eq:k=p:=by rw[←Qo hk hdk hPeq,hPcard]
 subst hk_eq
 have hp_big:5049≤ p:=by omega
 have hd_pos:0< d:=hdk (by omega)
 set Q:=S \ P
 have hQcard:Q.card=q:=by have h1:Q.card+P.card=m:=Yb hPS;omega
 have hper_w:∀ w∈Q,m^2≤100*((Qb S).filter (fun t=>w∈t/\(t.erase w)⊆P)).card:=by
  intro w hwQ;obtain⟨hwS,hwP⟩:=Ye.mp hwQ
  by_cases hmod:w % d=a % d
  ·exact X7 hPS hPcard hPmax hPeq hm rfl hq2 hd_pos hwS hwP hmod
  ·set Lset:=(range p).filter (fun i=>a+i*d< w)
   set k0:=Lset.card
   have hk0_le:k0≤ p:=(card_filter_le _ _).trans (by rw[card_range])
   have hsplit_idx:(∀ i< k0,a+i*d< w)/\(∀ i,k0≤ i->i< p->w< a+i*d):=by
    have hdown:∀ i j,j∈Lset->i≤ j->i∈Lset:=by
     intro i j hj hij;obtain⟨hjR,hjwt⟩:=Za.mp hj;rw[mem_range] at hjR
     exact Za.mpr ⟨mem_range.mpr (by omega),lt_of_le_of_lt (Nat.add_le_add_left (Yc d hij) a) hjwt⟩
    have hLeq:Lset=range k0:=by
     ext i
     constructor
     ·intro hi
      rw[mem_range]
      have hsub:range (i+1)⊆Lset:=fun j hj =>
       hdown j i hi (Nat.lt_succ_iff.mp (mem_range.mp hj))
      have hle:i+1≤ k0:=by simpa only [card_range] using Zm hsub
      omega
     ·intro hi
      rw[mem_range] at hi;by_contra hnot
      have hsub:Lset⊆range i:=by
       intro j hj;rw[mem_range]
       by_contra hge;exact hnot (hdown i j hj (by omega))
      have hle:k0≤ i:=by simpa only [card_range] using Zm hsub
      omega
    constructor
    ·intro i hi
     have:i∈Lset:=by rw[hLeq];exact mem_range.mpr hi
     exact (Za.mp this).2
    ·intro i hi1 hi2
     have hnot:i∉Lset:=by rw[hLeq,mem_range];omega
     have hge:w≤ a+i*d:=by
      by_contra hlt;exact hnot (Za.mpr ⟨mem_range.mpr hi2,by omega⟩)
     have hne:w≠a+i*d:=fun h=>hmod (by rw[h,Nat.add_mul_mod_self_right])
     omega
   rcases le_or_gt k0 (p-k0) with hRbig|hLbig
   ·refine W7 (b:=a+k0*d) (r:=p-k0) (dir:=true)
     hPS hPcard hPeq hm rfl hq2 hd_pos hwS hmod (by omega) (by omega) (by omega) ?_ ?_ ?_
    ·intro i hi
     simp only[↓reduceIte]
     refine (hPeq _).mpr ⟨k0+i,by omega,by ring⟩
    ·simp only[↓reduceIte]
     exact hsplit_idx.2 k0 le_rfl (by omega)
    ·intro i _
     simp only[↓reduceIte]
     have:a+k0*d+i*d=a+(k0+i)*d:=by ring
     rw[this,Nat.add_mul_mod_self_right]
   ·refine W7 (b:=a+(k0-1)*d) (r:=k0) (dir:=false)
     hPS hPcard hPeq hm rfl hq2 hd_pos hwS hmod (by omega) (by omega) (by omega) ?_ ?_ ?_
    ·intro i hi
     simp only[Bool.false_eq_true,↓reduceIte]
     refine (hPeq _).mpr ⟨k0-1-i,by omega,?_⟩
     have:(k0-1-i)*d+i*d=(k0-1)*d:=by rw[←Nat.add_mul];congr 1;omega
     omega
    ·simp only[Bool.false_eq_true,↓reduceIte]
     exact⟨hsplit_idx.1 (k0-1) (by omega),by omega⟩
    ·intro i hi
     simp only[Bool.false_eq_true,↓reduceIte]
     have heq:a+(k0-1)*d-i*d=a+(k0-1-i)*d:=by
      have:(k0-1-i)*d+i*d=(k0-1)*d:=by rw[←Nat.add_mul];congr 1;omega
      omega
     rw[heq,Nat.add_mul_mod_self_right]
 have hdisj:Set.PairwiseDisjoint (Q:Set ℕ)
   (fun w=>(Qb S).filter (fun t=>w∈t/\t.erase w⊆P)):=by
  intro w₁ hw₁ w₂ hw₂ hne;simp only[Function.onFun];rw[Zk];intro t ht1 ht2;have h1:=(Za.mp ht1).2;have h2:=(Za.mp ht2).2;have hw2P:w₂∉P:=(Ye.mp (Zc.mp hw₂)).2;have hw2_er:w₂∈t.erase w₁:=Zw.mpr ⟨hne.symm,h2.1⟩;exact hw2P (h1.2 hw2_er)
 have hsub_bt:Q.biUnion (fun w=>(Qb S).filter (fun t=>w∈t/\t.erase w⊆P))⊆Qb S:=by intro t ht;obtain⟨w,-,htw⟩:=mem_biUnion.mp ht;exact (Za.mp htw).1
 calc q*m^2=∑ _w∈Q,m^2:=by rw[Finset.sum_const,hQcard,smul_eq_mul]
   _≤∑ w∈Q,100*((Qb S).filter (fun t=>w∈t/\t.erase w⊆P)).card :=
       Finset.sum_le_sum hper_w
   _=100*∑ w∈Q,((Qb S).filter (fun t=>w∈t/\t.erase w⊆P)).card:=by
       rw[Finset.mul_sum]
   _=100*(Q.biUnion (fun w=>(Qb S).filter (fun t=>w∈t/\t.erase w⊆P))).card:=by
       rw[card_biUnion hdisj]
   _≤100*(Qb S).card:=Yd 100 (Zm hsub_bt)
lemma Qr (N A C:ℕ) (F:Zf (Zf ℕ))
  (hF:Zt N F)
  (hbad:∀ S∈F,A≤ C*(Qb S).card) :
  F.card*A≤ C*N.choose 3:=by
 have hdisj:Set.PairwiseDisjoint (F:Set (Zf ℕ)) Qb:=by
  intro S hS T hT hST;simp only[Function.onFun];rw[Zk];intro t htS htT
  exact We hF (Zc.mp hS) (Zc.mp hT) hST
   ((Qh S t).mp htS) ((Qh T t).mp htT).2.1
 have hsub:F.biUnion Qb⊆(Icc 1 N).powersetCard 3:=by intro t ht;obtain⟨S,hS,htS⟩:=mem_biUnion.mp ht;have hb:=(Qh S t).mp htS;exact Zz.mpr ⟨hb.2.1.trans (Zy.mp (hF.1 hS)),hb.1⟩
 calc F.card*A=∑ _S∈F,A:=by rw[Finset.sum_const,smul_eq_mul]
   _≤∑ S∈F,C*(Qb S).card:=Finset.sum_le_sum hbad
   _=C*∑ S∈F,(Qb S).card:=by rw[Finset.mul_sum]
   _=C*(F.biUnion Qb).card:=by rw[card_biUnion hdisj]
   _≤ C*((Icc 1 N).powersetCard 3).card:=Yd C (Zm hsub)
   _=C*N.choose 3:=by rw[card_powersetCard,Nat.card_Icc];simp
lemma Wq (N:ℕ):6*N.choose 3≤ N^3:=by
 have h:=Nat.descFactorial_eq_factorial_mul_choose N 3
 have hfac:Nat.factorial 3=6:=by decide
 rw[hfac] at h;rw[←h];simp only[Nat.descFactorial_succ,Nat.descFactorial_zero,mul_one,Nat.sub_zero];have h1:N-1≤ N:=Nat.sub_le N 1;have h2:N-2≤ N:=Nat.sub_le N 2
 calc (N-2)*((N-1)*N)≤ N*(N*N):=Nat.mul_le_mul h2 (Yc N h1)
   _=N^3:=by ring
lemma W8 {S:Zf ℕ} (hne:S.Nonempty) (hnot:¬ IsAP S) :Qc S< S.card:=by
 obtain⟨P,hPS,hPAP,hPcard,-⟩:=Wo S hne;have hle:P.card≤ S.card:=Zm hPS
 rcases lt_or_eq_of_le hle with hlt|heq
 ·omega
 ·exfalso
  have hPe:P=S:=eq_of_subset_of_card_le hPS (le_of_eq heq.symm);exact hnot (hPe ▸ hPAP)
lemma Xs (N s:ℕ) (hs:5100≤ s) (Q:Zf (Zf ℕ))
  (hQ:Zt N Q)
  (hnonAP:∀ S∈Q,¬ IsAP S)
  (hsize:∀ S∈Q,s≤ S.card) :
  (Q.card:ℝ)≤70*(N:ℝ)^3/(s:ℝ)^2:=by
 set Q1:=Q.filter (fun S=>S.card≤100*(S.card-Qc S))
 set Q2:=Q.filter (fun S=>¬ (S.card≤100*(S.card-Qc S)))
 have hQpart:Q.card=Q1.card+Q2.card :=(card_filter_add_card_filter_not (s:=Q)
   (p:=fun S=>S.card≤100*(S.card-Qc S))).symm
 have hQ1_sub:Zt N Q1:=by
  refine⟨(Zl _ _).trans hQ.1,?_⟩
  intro S hS T hT hST
  exact hQ.2 (Zc.mpr (Zl _ _ (Zc.mp hS)))
   (Zc.mpr (Zl _ _ (Zc.mp hT))) hST
 have hQ2_sub:Zt N Q2:=by
  refine⟨(Zl _ _).trans hQ.1,?_⟩
  intro S hS T hT hST
  exact hQ.2 (Zc.mpr (Zl _ _ (Zc.mp hS)))
   (Zc.mpr (Zl _ _ (Zc.mp hT))) hST
 have hQ1_bd:Q1.card*(s*(s-1))≤200*N.choose 3:=by
  refine Qr N (s*(s-1)) 200 Q1 hQ1_sub fun S hS=>?_
  obtain⟨hSQ,hcond⟩:=Za.mp hS;have hm:s≤ S.card:=hsize S hSQ
  have hc1:=Vu S (by omega)
  calc s*(s-1)≤ S.card*(S.card-1):=Nat.mul_le_mul hm (Nat.sub_le_sub_right hm 1)
    _≤(100*(S.card-Qc S))*(S.card-1):=Yc _ hcond
    _=100*((S.card-1)*(S.card-Qc S)):=by ring
    _≤100*(2*(Qb S).card):=Yd 100 hc1
    _=200*(Qb S).card:=by ring
 have hQ2_bd:Q2.card*s^2≤100*N.choose 3:=by
  refine Qr N (s^2) 100 Q2 hQ2_sub fun S hS=>?_
  obtain⟨hSQ,hcond⟩:=Za.mp hS;have hm:s≤ S.card:=hsize S hSQ
  have hlt:=W8 (card_pos.mp (by omega)) (hnonAP S hSQ)
  have hc2:=Xu S (by omega) (by omega) (by omega)
  calc s^2≤ S.card^2:=Nat.pow_le_pow_left hm 2
    _=1*S.card^2:=by ring
    _≤(S.card-Qc S)*S.card^2:=Yc _ (by omega)
    _≤100*(Qb S).card:=hc2
 have hch:=Wq N
 have hQ1N:6*(Q1.card*(s*(s-1)))≤200*N^3:=by
  calc 6*(Q1.card*(s*(s-1)))≤6*(200*N.choose 3):=Yd 6 hQ1_bd
    _=200*(6*N.choose 3):=by ring
    _≤200*N^3:=Yd 200 hch
 have hQ2N:6*(Q2.card*s^2)≤100*N^3:=by
  calc 6*(Q2.card*s^2)≤6*(100*N.choose 3):=Yd 6 hQ2_bd
    _=100*(6*N.choose 3):=by ring
    _≤100*N^3:=Yd 100 hch
 have hQ1R:6*(Q1.card:ℝ)*((s:ℝ)*((s:ℝ)-1))≤200*(N:ℝ)^3:=by
  have hcast:((6*(Q1.card*(s*(s-1))):ℕ):ℝ)≤((200*N^3:ℕ):ℝ):=by exact_mod_cast hQ1N
  push_cast [Nat.cast_sub (by omega:1≤ s)] at hcast
  linarith
 have hQ2R:6*((Q2.card:ℝ)*(s:ℝ)^2)≤100*(N:ℝ)^3:=by exact_mod_cast hQ2N
 have hsR:(5100:ℝ)≤(s:ℝ):=by exact_mod_cast hs
 have hQpartR:(Q.card:ℝ)=(Q1.card:ℝ)+(Q2.card:ℝ):=by exact_mod_cast hQpart
 have hQ1_sq:5*((Q1.card:ℝ)*(s:ℝ)^2)≤200*(N:ℝ)^3:=by
  have hs56:5*(s:ℝ)^2≤6*((s:ℝ)*((s:ℝ)-1)):=by nlinarith
  have hmul:5*((Q1.card:ℝ)*(s:ℝ)^2)≤6*(Q1.card:ℝ)*((s:ℝ)*((s:ℝ)-1)):=by nlinarith[Nat.cast_nonneg (α:=ℝ) Q1.card]
  linarith
 rw[le_div_iff₀ (by positivity:(0:ℝ)<(s:ℝ)^2)]
 nlinarith[Nat.cast_nonneg (α:=ℝ) N]

end Szabo272
