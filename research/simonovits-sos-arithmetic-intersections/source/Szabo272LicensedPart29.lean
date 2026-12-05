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
public import Szabo272LicensedPart28

@[expose] public section
namespace Szabo272
open Finset Filter Asymptotics
open Real (log)
lemma Ko (mod2:Bool) {m m1 y:ℝ}
  (hm:1/12≤ m) (hmm1:m≤ m1) (hy:0≤ y) (hsum:m1+y≤1) :
  CaseBBoundOK mod2 m m1 y:=by
 by_cases h1:1/2≤ m
 ·exact Km mod2 h1 hmm1 hy hsum
 ·push Not at h1
  by_cases h2:45/100≤ m
  ·exact Kl mod2 h2 h1.le hmm1 hy hsum
  ·push Not at h2
   have hm_lo:((2310:Nat):ℝ)/(CaseBCert.DD:ℝ)≤ m:=by
    have:((2310:Nat):ℝ)/(CaseBCert.DD:ℝ)=1/12:=by norm_num[CaseBCert.DD]
    linarith
   have hm_up:m≤((12474:Nat):ℝ)/(CaseBCert.DD:ℝ):=by
    have:((12474:Nat):ℝ)/(CaseBCert.DD:ℝ)=45/100:=by norm_num[CaseBCert.DD]
    linarith
   have hm1_lo:((2310:Nat):ℝ)/(CaseBCert.DD:ℝ)≤ m1:=hm_lo.trans hmm1
   have hm1_up:m1≤((27720:Nat):ℝ)/(CaseBCert.DD:ℝ):=by
    have:((27720:Nat):ℝ)/(CaseBCert.DD:ℝ)=1:=by norm_num[CaseBCert.DD]
    linarith
   have hy_lo:((0:Nat):ℝ)/(CaseBCert.DD:ℝ)≤ y:=by simpa using hy
   have hy_up:y≤((27720:Nat):ℝ)/(CaseBCert.DD:ℝ):=by
    have:((27720:Nat):ℝ)/(CaseBCert.DD:ℝ)=1:=by norm_num[CaseBCert.DD]
    linarith
   cases mod2
   ·exact CaseBCert.Vd false CaseBCert.treeF 2310 2310 0 12474 27720 27720
     (by decide) (by decide) (by decide) CaseBCert.midsF CaseBCert.okF
     hm_lo hm_up hm1_lo hm1_up hy_lo hy_up hmm1 hy hsum
   ·exact CaseBCert.Vd true CaseBCert.treeT 2310 2310 0 12474 27720 27720
     (by decide) (by decide) (by decide) CaseBCert.midsT CaseBCert.okT
     hm_lo hm_up hm1_lo hm1_up hy_lo hy_up hmm1 hy hsum
lemma Qd {N:ℕ} {F G:Zf (Zf ℕ)}
  (hF:Zt N F) (hGF:G⊆F):Zt N G :=
 ⟨hGF.trans hF.1,fun _ hS _ hT hST =>
  hF.2 (Zc.mpr (hGF (Zc.mp hS)))
   (Zc.mpr (hGF (Zc.mp hT))) hST⟩
lemma Qe {N:ℕ} {F:Zf (Zf ℕ)}
  (hF:Zt N F) {A B:Zf ℕ} (hA:A∈F) (hB:B∈F) (hAB:A≠B) :
  (A∩B).Nonempty:=by
 obtain⟨l,hl,hl'⟩:=hF.2 (Zc.mpr hA) (Zc.mpr hB) hAB;obtain⟨a,d,k,hk,-,hX⟩:=Qn (A∩B) l hl hl'
 exact⟨a,(hX a).mpr ⟨0,hk,by simp⟩⟩
lemma Vn {X:Zf ℕ} (hAP:IsAP X) :∃ l:ℕ∞,0< l/\(SetLike.coe X).IsAPOfLength l:=by
 obtain⟨a,d,k,hk,hdk,hX⟩:=hAP
 refine⟨(k:ℕ∞),by exact_mod_cast hk,a,d,?_,?_⟩
 ·rw[ENat.card_coe_set_eq,Set.encard_coe_eq_coe_finsetCard,Qo hk hdk hX]
 ·ext x
  simp only[Zc,Set.mem_ofPred_eq,smul_eq_mul];rw[hX x]
  constructor
  ·rintro⟨i,hi,rfl⟩;exact⟨i,by exact_mod_cast hi,rfl⟩
  ·rintro⟨i,hi,rfl⟩;exact⟨i,by exact_mod_cast hi,rfl⟩
lemma Wz (N:ℕ) (hN:1≤ N) (P:Zf (Zf ℕ))
  (hP:Zt N P)
  (hAP:∀ A∈P,IsAP A/\2≤ A.card/\2≤ apStep A) :
  (P.card:ℝ)≤(129/800:ℝ)*(N:ℝ)^2+12*(N:ℝ)*(log (N:ℝ)+2):=by
 have hsub:∀ A∈P,A⊆Icc 1 N:=fun A hA=>Zy.mp (hP.1 hA)
 have hpart:P.card=∑ d∈Icc 2 N,(P.filter (fun A=>apStep A=d)).card:=by
  rw[←card_biUnion]
  ·congr 1;ext A
   simp only[mem_biUnion,Zb,Za]
   constructor
   ·intro hA
    have hspec:=Qg (hsub A hA) (hAP A hA).1 (hAP A hA).2.1;exact⟨apStep A,⟨(hAP A hA).2.2,hspec.2.1⟩,hA,rfl⟩
   ·rintro⟨_,_,hA,_⟩;exact hA
  ·intro d₁ _ d₂ _ hne
   simp only[Function.onFun];rw[Zk];intro A h1 h2;exact hne ((Za.mp h1).2.symm.trans (Za.mp h2).2)
 have hper_d:∀ d∈Icc 2 N,((P.filter (fun A=>apStep A=d)).card:ℝ) ≤(N:ℝ)^2/(4*(d:ℝ)^2)+4*(N:ℝ)/(d:ℝ)+4:=by
  intro d hd
  have hd1:1≤ d:=by have:=(Zb.mp hd).1;omega
  have hbd:=Ws 1 N d 0 hd1 hN (P.filter (fun A=>apStep A=d))
   (fun A hA=>hsub A (Za.mp hA).1)
   (fun A hA=>by
    obtain⟨hAP',heq⟩:=Za.mp hA;obtain⟨-,-,x₀,k,hk2,-,hX⟩:=Qg (hsub A hAP') (hAP A hAP').1 (hAP A hAP').2.1;rw[heq] at hX;exact⟨x₀,k,hk2,Nat.zero_le _,hX⟩)
   (fun A hA B hB hAB=>Qe hP (Za.mp hA).1 (Za.mp hB).1 hAB)
  have hN1:(((N-1:ℕ):ℝ)/(d:ℝ))≤(N:ℝ)/(d:ℝ) :=div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1) (by positivity)
  have hf1:=Xr (((N-1:ℕ):ℝ)/(d:ℝ)) 0 (by positivity) le_rfl
  have hsq:(((N-1:ℕ):ℝ)/(d:ℝ))^2/4≤(N:ℝ)^2/(4*(d:ℝ)^2):=by
   have h1:(((N-1:ℕ):ℝ)/(d:ℝ))^2≤((N:ℝ)/(d:ℝ))^2 :=pow_le_pow_left₀ (by positivity) hN1 2
   have h2:((N:ℝ)/(d:ℝ))^2/4=(N:ℝ)^2/(4*(d:ℝ)^2):=by ring
   linarith
  have h4:4*((N:ℝ)/(d:ℝ))=4*(N:ℝ)/(d:ℝ):=by ring
  linarith
 have hIcc1:Icc 1 N=insert 1 (Icc 2 N):=by ext x;simp only[Zb,Zx];omega
 have h1not:(1:ℕ)∉Icc 2 N:=by simp
 have hinv_sq:∑ d∈Icc 2 N,(1:ℝ)/(d:ℝ)^2≤645/1000:=by have hfull:=W3 N;rw[hIcc1,Finset.sum_insert h1not] at hfull;simp only[one_div] at hfull ⊢;norm_num at hfull;linarith
 have hsum_main:∑ d∈Icc 2 N,(N:ℝ)^2/(4*(d:ℝ)^2) ≤(129/800:ℝ)*(N:ℝ)^2:=by
  have heq:∑ d∈Icc 2 N,(N:ℝ)^2/(4*(d:ℝ)^2) =((N:ℝ)^2/4)*∑ d∈Icc 2 N,(1:ℝ)/(d:ℝ)^2:=by
   rw[Finset.mul_sum];refine Finset.sum_congr rfl fun d _=>?_;ring
  rw[heq];nlinarith
 have hsum_harm:∑ d∈Icc 2 N,4*(N:ℝ)/(d:ℝ) ≤4*(N:ℝ)*(log (N:ℝ)+1):=by
  have heq:∑ d∈Icc 2 N,4*(N:ℝ)/(d:ℝ) =4*(N:ℝ)*∑ d∈Icc 2 N,(1:ℝ)/(d:ℝ):=by
   rw[Finset.mul_sum];refine Finset.sum_congr rfl fun d _=>?_;ring
  rw[heq]
  have hle:∑ d∈Icc 2 N,(1:ℝ)/(d:ℝ)≤∑ d∈Icc 1 N,(1:ℝ)/(d:ℝ) :=sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by omega) le_rfl) (fun _ _ _=>by positivity)
  have hhm:=Q0 N hN
  have hN0:(0:ℝ)≤4*(N:ℝ):=by positivity
  nlinarith
 have hsum_four:∑ _d∈Icc 2 N,(4:ℝ)≤4*(N:ℝ):=by
  rw[Finset.sum_const,Nat.card_Icc,nsmul_eq_mul]
  have:((N+1-2:ℕ):ℝ)≤(N:ℝ):=by exact_mod_cast (by omega:N+1-2≤ N)
  linarith
 have hlog0:0≤ log (N:ℝ):=Real.log_nonneg (by exact_mod_cast hN)
 calc (P.card:ℝ)
     = ∑ d∈Icc 2 N,((P.filter (fun A=>apStep A=d)).card:ℝ):=by exact_mod_cast hpart
   _≤∑ d∈Icc 2 N,((N:ℝ)^2/(4*(d:ℝ)^2)+4*(N:ℝ)/(d:ℝ)+4) :=
       Finset.sum_le_sum hper_d
   _=(∑ d∈Icc 2 N,(N:ℝ)^2/(4*(d:ℝ)^2)) +
       (∑ d∈Icc 2 N,4*(N:ℝ)/(d:ℝ)) +
       (∑ _d∈Icc 2 N,(4:ℝ)):=by simp only[Finset.sum_add_distrib]
   _≤(129/800:ℝ)*(N:ℝ)^2+4*(N:ℝ)*(log (N:ℝ)+1)+4*(N:ℝ):=by linarith
   _≤(129/800:ℝ)*(N:ℝ)^2+12*(N:ℝ)*(log (N:ℝ)+2):=by nlinarith
lemma Kn {L m s:ℝ} (hs:0< s):fInt (L*s) (m*s)=fInt L m*s^2:=by
 unfold fInt;have hlt:L*s< m*s↔L< m:=mul_lt_mul_iff_left₀ hs
 have h2m:2*(m*s)≤ L*s↔2*m≤ L:=by
  have:2*(m*s)=(2*m)*s:=by ring
  rw[this];exact mul_le_mul_iff_left₀ hs
 by_cases h1:L< m
 ·rw[if_pos (hlt.mpr h1),if_pos h1,zero_mul]
 ·rw[if_neg (mt hlt.mp h1),if_neg h1]
  by_cases h2:2*m≤ L
  ·rw[if_pos (h2m.mpr h2),if_pos h2];ring
  ·rw[if_neg (mt h2m.mp h2),if_neg h2];ring
lemma Qy (N a b d m_nat:ℕ) {L:ℝ}
  (hN:1≤ N) (hd:1≤ d) (hL1:L≤1)
  (hba:a≤ b->((b-a:ℕ):ℝ)≤ L*(N:ℝ))
  (F:Zf (Zf ℕ))
  (hsub:∀ A∈F,A⊆Icc a b)
  (hstep:∀ A∈F,∃ x₀ k,2≤ k/\m_nat≤ k/\∀ x,x∈A↔∃ i< k,x=x₀+i*d)
  (hmeet:∀ A∈F,∀ B∈F,A≠B->(A∩B).Nonempty) :
  (F.card:ℝ)≤ fInt (L/(d:ℝ)) ((m_nat:ℝ)/(N:ℝ))*(N:ℝ)^2+8*(N:ℝ):=by
 have hNpos:(0:ℝ)<(N:ℝ):=by exact_mod_cast (by omega:0< N)
 have hdpos:(0:ℝ)<(d:ℝ):=by exact_mod_cast (by omega:0< d)
 rcases le_or_gt a b with hab|hlt
 ·have hbd:=Ws a b d m_nat hd hab F hsub hstep hmeet
  have hL_le:(((b-a:ℕ):ℝ)/(d:ℝ))≤(L/(d:ℝ))*(N:ℝ):=by
   have h1:(((b-a:ℕ):ℝ)/(d:ℝ))≤(L*(N:ℝ))/(d:ℝ) :=div_le_div_of_nonneg_right (hba hab) hdpos.le
   linarith[show (L*(N:ℝ))/(d:ℝ)=(L/(d:ℝ))*(N:ℝ) by ring]
  have hf1:fInt (((b-a:ℕ):ℝ)/(d:ℝ)) (m_nat:ℝ) ≤ fInt ((L/(d:ℝ))*(N:ℝ)) (((m_nat:ℝ)/(N:ℝ))*(N:ℝ)):=by
   rw[div_mul_cancel₀ _ hNpos.ne']
   exact Wf (by positivity) hL_le (by positivity)
  rw[Kn hNpos] at hf1
  have h4:4*(((b-a:ℕ):ℝ)/(d:ℝ))+4≤8*(N:ℝ):=by
   have h1:(L/(d:ℝ))*(N:ℝ)≤(N:ℝ):=by
    have hLd:L/(d:ℝ)≤1:=by
     rw[div_le_one hdpos];exact hL1.trans (by exact_mod_cast hd)
    nlinarith
   have hN1:(1:ℝ)≤(N:ℝ):=by exact_mod_cast hN
   linarith
  linarith
 ·have hF0:F=∅:=by
   rw[eq_empty_iff_forall_notMem];intro A hA;obtain⟨x₀,k,hk2,-,hX⟩:=hstep A hA
   have hx0:x₀∈Icc a b:=hsub A hA ((hX x₀).mpr ⟨0,by omega,by simp⟩)
   have:=Zb.mp hx0;omega
  rw[hF0,card_empty,Nat.cast_zero]
  have hf0:=Vf (L/(d:ℝ)) ((m_nat:ℝ)/(N:ℝ)) (by positivity)
  nlinarith[sq_nonneg (N:ℝ)]
def Qm (N:ℕ) (S:Zf ℕ):Zf ℕ:=S.image (fun x=>N+1-x)
def Ql (N:ℕ) (F:Zf (Zf ℕ)):Zf (Zf ℕ):=F.image (Qm N)
lemma Xz {N:ℕ} {S:Zf ℕ} (hS:S⊆Icc 1 N) :Qm N S⊆Icc 1 N:=by
 intro y hy;obtain⟨x,hx,rfl⟩:=Zi.mp hy;have hx':=Zb.mp (hS hx)
 exact Zb.mpr ⟨by omega,by omega⟩
lemma Wn {N:ℕ} {S:Zf ℕ} (hS:S⊆Icc 1 N) :Qm N (Qm N S)=S:=by
 ext y;simp only[Qm,Zi]
 constructor
 ·rintro⟨z,⟨x,hx,rfl⟩,rfl⟩
  have hx':=Zb.mp (hS hx)
  have:N+1-(N+1-x)=x:=by omega
  rwa[this]
 ·intro hy
  have hy':=Zb.mp (hS hy)
  exact⟨N+1-y,⟨y,hy,rfl⟩,by omega⟩

end Szabo272
