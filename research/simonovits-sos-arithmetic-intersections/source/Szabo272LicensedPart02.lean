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
public import Szabo272LicensedPart01

@[expose] public section
namespace Szabo272
open Finset Filter Asymptotics
open Real (log)
lemma Kp {S A:Zf ℕ} {a d k z u:ℕ} (hAS:A⊆S)
  (hA:∀ x,x∈A↔∃ i< k,x=a+i*d) (hz:z∈A) (hu:u∈A) (hzu:z≠u)
  (hadj:∀ w∈S,¬ (min z u< w/\w< max z u)) :
  0< d/\max z u-min z u=d:=by
 obtain⟨iz,hiz,hzeq⟩:=(hA z).mp hz;obtain⟨iu,hiu,hueq⟩:=(hA u).mp hu
 have hd:0< d:=by
  rcases Nat.eq_zero_or_pos d with rfl|hpos
  ·exfalso;apply hzu;simp[hzeq,hueq]
  ·exact hpos
 refine⟨hd,?_⟩
 rcases lt_trichotomy iz iu with hlt|heq|hgt
 ·obtain⟨t,ht⟩:=Nat.exists_eq_add_of_lt hlt
  have hu':u=z+t*d+d:=by rw[hzeq,hueq,ht];ring
  rcases Nat.eq_zero_or_pos t with rfl|htpos
  ·omega
  ·exfalso
   have hw:a+(iz+1)*d∈A:=(hA _).mpr ⟨iz+1,by omega,rfl⟩
   have htd:d≤ t*d:=Nat.le_mul_of_pos_left d htpos
   have hweq:a+(iz+1)*d=z+d:=by rw[hzeq];ring
   exact hadj (a+(iz+1)*d) (hAS hw) ⟨by omega,by omega⟩
 ·exfalso;exact hzu (by rw[hzeq,hueq,heq])
 ·obtain⟨t,ht⟩:=Nat.exists_eq_add_of_lt hgt
  have hz':z=u+t*d+d:=by rw[hzeq,hueq,ht];ring
  rcases Nat.eq_zero_or_pos t with rfl|htpos
  ·omega
  ·exfalso
   have hw:a+(iu+1)*d∈A:=(hA _).mpr ⟨iu+1,by omega,rfl⟩
   have htd:d≤ t*d:=Nat.le_mul_of_pos_left d htpos
   have hweq:a+(iu+1)*d=u+d:=by rw[hueq];ring
   exact hadj (a+(iu+1)*d) (hAS hw) ⟨by omega,by omega⟩
def Qk (S:Zf ℕ) (t:Zf ℕ):Prop :=t.card=3/\t⊆S/\∀ A:Zf ℕ,IsAP A->A⊆S->¬ (t⊆A)
lemma Wp {S:Zf ℕ} {z u v:ℕ} (hz:z∈S) (hu:u∈S) (hv:v∈S)
  (hzu:z≠u) (hadj:∀ w∈S,¬ (min z u< w/\w< max z u))
  (hvR:v∉Qf S z (max z u-min z u)) :
  Qk S {z,u,v}:=by
 have hzv:z≠v:=by intro h;subst h;exact hvR (Q4 hz _)
 have huv:u≠v:=by
  intro h;subst h
  set g:=max z u-min z u with hg_def
  have hgpos:0< g:=by omega
  have hmod_mm:min z u % g=max z u % g:=by have h1:g ∣ max z u-min z u:=dvd_refl g;exact (Nat.modEq_iff_dvd' (min_le_max:min z u≤ max z u)).mpr h1
  have humod:u % g=z % g:=by
   rcases le_total z u with hle|hge
   ·rw[Yl hle,Yi hle] at hmod_mm;exact hmod_mm.symm
   ·rw[Yj hge,Yk hge] at hmod_mm;exact hmod_mm
  apply hvR;rw[Qu]
  refine⟨hu,humod,fun y hy1 hy2 hym=>?_⟩
  rcases eq_or_lt_of_le hy1 with rfl|hlt1
  ·rcases le_total z u with hle|hge
   ·rw[Yl hle];exact hz
   ·rw[Yj hge];exact hu
  ·rcases eq_or_lt_of_le hy2 with rfl|hlt2
   ·rcases le_total z u with hle|hge
    ·rw[Yi hle];exact hu
    ·rw[Yk hge];exact hz
   ·exfalso
    have hmy:min z u % g=y % g:=by
     rcases le_total z u with hle|hge
     ·rw[Yl hle,hym]
     ·rw[Yj hge,humod,hym]
    have hdvd:g ∣ y-min z u:=(Nat.modEq_iff_dvd' (le_of_lt hlt1)).mp hmy
    have hle':=Nat.le_of_dvd (by omega:0< y-min z u) hdvd
    omega
 have hcard:({z,u,v}:Zf ℕ).card=3:=by
  rw[card_insert_of_notMem,card_insert_of_notMem,card_singleton]
  ·simp[huv]
  ·simp[hzu,hzv]
 refine⟨hcard,?_,?_⟩
 ·intro x hx
  simp only[Zx,Zj] at hx
  rcases hx with rfl|rfl|rfl <;> assumption
 ·intro A ⟨a,d,k,hk,hdk,hA⟩ hAS hsub
  have hzA:z∈A:=hsub (by simp)
  have huA:u∈A:=hsub (by simp)
  have hvA:v∈A:=hsub (by simp)
  obtain⟨hd,hgap⟩:=Kp hAS hA hzA huA hzu hadj;rw[hgap] at hvR;exact hvR (Qv hAS hd hA hzA hvA)
lemma We {N:ℕ} {F:Zf (Zf ℕ)} (hF:Zt N F)
  {S T t:Zf ℕ} (hS:S∈F) (hT:T∈F) (hST:S≠T) (hbad:Qk S t) :
  ¬ (t⊆T):=by
 intro htT;obtain⟨l,hl,hl'⟩:=hF.2 (Zc.mpr hS) (Zc.mpr hT) hST;have hAP:=Qn (S∩T) l hl hl';exact hbad.2.2 (S∩T) hAP Yf (Finset.subset_inter hbad.2.1 htT)
lemma Kk (N:ℕ) (hN:1≤ N):N.choose 2+1≤ Erdos272.maxArithInterCard N:=by
 let U:=(Icc 2 N).powersetCard 2
 let star:Zf (Zf ℕ) :=insert ({1}:Zf ℕ) ((Icc 2 N).image (fun x=>({1,x}:Zf ℕ)) ∪
   U.image (fun p=>insert 1 p))
 have h1_mem:1∈Icc 1 N:=Zb.mpr ⟨le_rfl,hN⟩
 have hstar_adm:Zt N star:=by
  refine⟨?_,?_⟩
  ·intro S hS
   rw[Zy];simp only[star,Zx,Zd,Zi,U,Zz] at hS
   rcases hS with rfl|⟨x,hx,rfl⟩|⟨p,⟨hp,-⟩,rfl⟩
   ·exact singleton_subset_iff.mpr h1_mem
   ·intro y hy
    simp only[Zx,Zj] at hy
    rcases hy with rfl|rfl
    ·exact h1_mem
    ·exact Zb.mpr ⟨by have:=(Zb.mp hx).1;omega,(Zb.mp hx).2⟩
   ·intro y hy
    rcases Zx.mp hy with rfl|hyp
    ·exact h1_mem
    ·have hx:=Zb.mp (hp hyp)
     exact Zb.mpr ⟨by omega,hx.2⟩
  ·intro S hS T hT hST
   have hS':S∈star:=Zc.mp hS;have hT':T∈star:=Zc.mp hT
   have h1S:1∈S:=by
    simp only[star,Zx,Zd,Zi] at hS'
    rcases hS' with rfl|⟨x,_,rfl⟩|⟨p,_,rfl⟩ <;> simp
   have h1T:1∈T:=by
    simp only[star,Zx,Zd,Zi] at hT'
    rcases hT' with rfl|⟨x,_,rfl⟩|⟨p,_,rfl⟩ <;> simp
   have hScard:S.card≤3:=by
    simp only[star,Zx,Zd,Zi,U,Zz] at hS'
    rcases hS' with rfl|⟨x,_,rfl⟩|⟨p,⟨-,hpc⟩,rfl⟩
    ·simp
    ·exact (card_insert_le _ _).trans (by simp)
    ·exact (card_insert_le _ _).trans (by omega)
   have hTcard:T.card≤3:=by
    simp only[star,Zx,Zd,Zi,U,Zz] at hT'
    rcases hT' with rfl|⟨x,_,rfl⟩|⟨p,⟨-,hpc⟩,rfl⟩
    ·simp
    ·exact (card_insert_le _ _).trans (by simp)
    ·exact (card_insert_le _ _).trans (by omega)
   have hle2:(S∩T).card≤2:=by
    by_contra hgt
    have h3:3≤(S∩T).card:=by omega
    have hSsub:S∩T⊆S:=Yf;have hTsub:S∩T⊆T:=Yg
    have heq1:S∩T=S:=eq_of_subset_of_card_le hSsub (by omega)
    have heq2:S∩T=T:=eq_of_subset_of_card_le hTsub (by omega)
    exact hST (heq1.symm.trans heq2)
   have hne:(S∩T).Nonempty:=⟨1,Zn.mpr ⟨h1S,h1T⟩⟩;obtain⟨a,d,k,hk,hdk,hAP⟩:=W4 hne hle2
   refine⟨(k:ℕ∞),by exact_mod_cast hk,a,d,?_,?_⟩
   ·rw[ENat.card_coe_set_eq,Set.encard_coe_eq_coe_finsetCard,Qo hk hdk hAP]
   ·ext x
    simp only[Zc,Set.mem_ofPred_eq,smul_eq_mul];rw[hAP x]
    constructor
    ·rintro⟨i,hi,rfl⟩;exact⟨i,by exact_mod_cast hi,rfl⟩
    ·rintro⟨i,hi,rfl⟩;exact⟨i,by exact_mod_cast hi,rfl⟩
 have hstar_card:star.card=N.choose 2+1:=by
  let A1:=(Icc 2 N).image (fun x=>({1,x}:Zf ℕ))
  let A2:=U.image (fun p=>insert 1 p)
  have hdisj12:Disjoint A1 A2:=by
   rw[Zk];intro S hS1 hS2;obtain⟨x,hx,rfl⟩:=Zi.mp hS1;obtain⟨p,hp,hpeq⟩:=Zi.mp hS2;have hx2:=(Zb.mp hx).1
   have h1p:1∉p:=fun h=>by
    have:=(Zb.mp ((Zz.mp hp).1 h)).1;omega
   have hc1:({1,x}:Zf ℕ).card=2:=by
    rw[card_insert_of_notMem (by simp;omega),card_singleton]
   have hc2:(insert 1 p).card=3:=by rw[card_insert_of_notMem h1p,(Zz.mp hp).2]
   rw[←hpeq] at hc1;omega
  have h1not:({1}:Zf ℕ)∉A1∪A2:=by
   simp only[Zd,A1,A2,Zi,not_or]
   refine⟨?_,?_⟩
   ·rintro⟨x,hx,heq⟩
    have hx2:=(Zb.mp hx).1
    have:x∈({1}:Zf ℕ):=by rw[←heq];simp
    simp at this;omega
   ·rintro⟨p,hp,heq⟩
    have h1p:1∉p:=fun h=>by
     have:=(Zb.mp ((Zz.mp hp).1 h)).1;omega
    have hc2:(insert 1 p).card=3:=by rw[card_insert_of_notMem h1p,(Zz.mp hp).2]
    rw[heq] at hc2;simp at hc2
  have hcardA1:A1.card=N-1:=by
   rw[card_image_of_injOn]
   ·rw[Nat.card_Icc];omega
   ·intro x hx y hy hxy
    have hx2:=(Zb.mp (Zc.mp hx)).1;have hy2:=(Zb.mp (Zc.mp hy)).1;have hxy':({1,x}:Zf ℕ)={1,y}:=hxy
    have:x∈({1,y}:Zf ℕ):=by rw[←hxy'];simp
    simp at this;omega
  have hcardA2:A2.card=(N-1).choose 2:=by
   rw[card_image_of_injOn]
   ·rw[card_powersetCard,Nat.card_Icc]
    have:N+1-2=N-1:=by omega
    rw[this]
   ·intro p hp q hq hpq
    have h1p:1∉p:=fun h=>by
     have:=(Zb.mp ((Zz.mp (Zc.mp hp)).1 h)).1;omega
    have h1q:1∉q:=fun h=>by
     have:=(Zb.mp ((Zz.mp (Zc.mp hq)).1 h)).1;omega
    have:=congrArg (fun s=>erase s 1) hpq
    simpa [erase_insert h1p,erase_insert h1q] using this
  show (insert ({1}:Zf ℕ) (A1∪A2)).card=N.choose 2+1
  rw[card_insert_of_notMem h1not,Zq hdisj12,hcardA1,hcardA2]
  rcases Nat.eq_or_lt_of_le hN with rfl|hN2
  ·simp
  ·obtain⟨M,rfl⟩:∃ M,N=M+1:=⟨N-1,by omega⟩
   simp only[Nat.add_sub_cancel,Nat.choose_succ_succ,Nat.choose_one_right]
 have hbdd:BddAbove {(#A:ℕ)|(A:Zf (Zf ℕ)) (_:Zt N A)}:=by
  refine⟨((Icc 1 N).powerset).card,?_⟩
  rintro _ ⟨A,hA,rfl⟩
  exact Zm hA.1
 unfold Erdos272.maxArithInterCard;rw[←hstar_card];exact le_csSup hbdd ⟨star,hstar_adm,rfl⟩

end Szabo272
