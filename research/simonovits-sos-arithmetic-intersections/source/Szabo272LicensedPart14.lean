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
public import Szabo272LicensedPart13

@[expose] public section
namespace Szabo272
open Finset Filter Asymptotics
open Real (log)
lemma Vs {S:Zf ℕ} {c:ℕ} (hc:c∈S) (hnot:¬ IsAP S) :∃ x y,x∈S/\y∈S/\x≠c/\y≠c/\x≠y/\Qk S {c,x,y}:=by
 have h3:3≤ S.card:=Wk ⟨c,hc⟩ hnot
 have hne:(S.erase c).Nonempty:=card_pos.mp (by rw[card_erase_of_mem hc];omega)
 obtain⟨x₁,hx₁_er,hx₁_min⟩:=exists_min_image (S.erase c) (fun x=>max x c-min x c) hne
 obtain⟨hne_x1,hx₁S⟩:=Zw.mp hx₁_er;set d₁:=max x₁ c-min x₁ c
 have hd₁_pos:0< d₁:=by
  rcases lt_or_gt_of_ne hne_x1 with hlt|hgt
  ·dsimp only[d₁];rw[Yi hlt.le,Yl hlt.le];omega
  ·dsimp only[d₁];rw[Yk hgt.le,Yj hgt.le];omega
 have hadj:∀ w∈S,¬ (min c x₁< w/\w< max c x₁):=by
  intro w hwS hbtw
  have hne_wc:w≠c:=by
   rcases lt_or_gt_of_ne hne_x1 with hlt|hgt
   ·rw[Yj hlt.le,Yk hlt.le] at hbtw;omega
   ·rw[Yl hgt.le,Yi hgt.le] at hbtw;omega
  have hle:=hx₁_min w (Zw.mpr ⟨hne_wc,hwS⟩);dsimp only[d₁] at hle
  rcases lt_or_gt_of_ne hne_x1 with hlt|hgt
  ·rw[Yj hlt.le,Yk hlt.le] at hbtw
   rw[Yi hlt.le,Yl hlt.le,Yi (le_of_lt hbtw.2),Yl (le_of_lt hbtw.2)] at hle;omega
  ·rw[Yl hgt.le,Yi hgt.le] at hbtw
   rw[Yk hgt.le,Yj hgt.le,Yk (le_of_lt hbtw.1),Yj (le_of_lt hbtw.1)] at hle;omega
 have hne_sdiff:(S \ Qf S c d₁).Nonempty:=by by_contra hemp;rw[not_nonempty_iff_eq_empty,sdiff_eq_empty_iff_subset] at hemp;have heq:S=Qf S c d₁:=Finset.Subset.antisymm hemp (Qz S c d₁);exact hnot (heq ▸ Wh hd₁_pos hc)
 obtain⟨y,hy⟩:=hne_sdiff;obtain⟨hyS,hyR⟩:=Ye.mp hy
 have hne_yc:y≠c:=fun h=>hyR (h ▸ Q4 hc d₁)
 have hx₁R:x₁∈Qf S c d₁:=by
  rw[Qu]
  refine⟨hx₁S,?_,fun w hw1 hw2 hwmod=>?_⟩
  ·rcases lt_or_gt_of_ne hne_x1 with hlt|hgt
   ·have hd1:d₁=c-x₁:=by dsimp only[d₁];rw[Yi hlt.le,Yl hlt.le]
    exact (Nat.modEq_iff_dvd' hlt.le).mpr ⟨1,by omega⟩
   ·have hd1:d₁=x₁-c:=by dsimp only[d₁];rw[Yk hgt.le,Yj hgt.le]
    exact ((Nat.modEq_iff_dvd' hgt.le).mpr ⟨1,by omega⟩).symm
  ·rcases lt_or_gt_of_ne hne_x1 with hlt|hgt
   ·have hd1:d₁=c-x₁:=by dsimp only[d₁];rw[Yi hlt.le,Yl hlt.le]
    rw[Yj hlt.le] at hw1;rw[Yk hlt.le] at hw2
    rcases eq_or_lt_of_le hw1 with rfl|h1
    ·exact hx₁S
    ·rcases eq_or_lt_of_le hw2 with rfl|h2
     ·exact hc
     ·exfalso
      have hdvd:d₁ ∣ c-w:=(Nat.modEq_iff_dvd' hw2).mp hwmod
      have hle:d₁≤ c-w:=Nat.le_of_dvd (by omega) hdvd
      omega
   ·have hd1:d₁=x₁-c:=by dsimp only[d₁];rw[Yk hgt.le,Yj hgt.le]
    rw[Yl hgt.le] at hw1;rw[Yi hgt.le] at hw2
    rcases eq_or_lt_of_le hw1 with rfl|h1
    ·exact hc
    ·rcases eq_or_lt_of_le hw2 with rfl|h2
     ·exact hx₁S
     ·exfalso
      have hdvd:d₁ ∣ w-c:=(Nat.modEq_iff_dvd' hw1).mp hwmod.symm
      have hle:d₁≤ w-c:=Nat.le_of_dvd (by omega) hdvd
      omega
 have hne_yx1:y≠x₁:=fun h=>hyR (h ▸ hx₁R)
 have hd₁_sym:max c x₁-min c x₁=d₁:=by rw[max_comm,min_comm]
 have hbad:=Wp hc hx₁S hyS hne_x1.symm hadj (hd₁_sym.symm ▸ hyR);exact⟨x₁,y,hx₁S,hyS,hne_x1,hne_yc,hne_yx1.symm,hbad⟩
noncomputable def Qs (c:ℕ) (S:Zf ℕ):Zf (Zf ℕ) :=((Qb S).filter (fun t=>c∈t)).image (fun t=>t.erase c)
lemma Wm (c:ℕ) (S e:Zf ℕ) :e∈Qs c S↔c∉e/\e.card=2/\Qk S (insert c e):=by
 unfold Qs;simp only[Zi,Za,Qh]
 constructor
 ·rintro⟨t,⟨hbad,hct⟩,rfl⟩
  refine⟨notMem_erase c t,?_,?_⟩
  ·rw[card_erase_of_mem hct,hbad.1]
  ·rwa[insert_erase hct]
 ·rintro⟨hce,he2,hbad⟩
  exact⟨insert c e,⟨hbad,mem_insert_self c e⟩,erase_insert hce⟩
lemma Wd {N c:ℕ} {S:Zf ℕ} (hsub:S⊆Icc 1 N) :Qs c S⊆((Icc 1 N).erase c).powersetCard 2:=by
 intro e he;obtain⟨hce,he2,hbad⟩:=(Wm c S e).mp he
 refine Zz.mpr ⟨fun x hx=>?_,he2⟩
 exact Zw.mpr ⟨fun h=>hce (h ▸ hx),hsub (hbad.2.1 (mem_insert_of_mem hx))⟩
lemma W6 {N c:ℕ} {F:Zf (Zf ℕ)} (hF:Zt N F)
  {S T:Zf ℕ} (hS:S∈F) (hT:T∈F) (hST:S≠T) (hcT:c∈T) :
  Disjoint (Qs c S) (Qs c T):=by
 rw[Zk];intro e heS heT;have hbS:=((Wm c S e).mp heS).2.2;have hbT:=((Wm c T e).mp heT).2.2
 exact We hF hS hT hST hbS (insert_subset_iff.mpr ⟨hcT,fun x hx =>
  hbT.2.1 (mem_insert_of_mem hx)⟩)
lemma Qt {N c:ℕ} {F:Zf (Zf ℕ)} (hF:Zt N F)
  {S A:Zf ℕ} (hS:S∈F) (hA:A∈F) (hSA:S≠A) (hcA:c∈A)
  {e:Zf ℕ} (he:e∈Qs c S):¬ (e⊆A):=by
 intro heA;have hbS:=((Wm c S e).mp he).2.2;exact We hF hS hA hSA hbS (insert_subset_iff.mpr ⟨hcA,heA⟩)
noncomputable def Qa (c:ℕ) (P:Zf ℕ) (Sc:Zf (Zf ℕ)):Zf (Zf ℕ) :=Sc.filter (fun S=>∃ e∈Qs c S,(e∩P).Nonempty)
lemma Qp (c:ℕ) (P:Zf ℕ) (Sc:Zf (Zf ℕ)) (S:Zf ℕ) :S∈Qa c P Sc↔S∈Sc/\∃ e∈Qs c S,(e∩P).Nonempty:=by
 unfold Qa;exact Za
lemma Qx (c:ℕ) (P:Zf ℕ) (Sc:Zf (Zf ℕ)) :Qa c P Sc⊆Sc:=by
 unfold Qa;exact Zl _ _
def Qj (N c:ℕ) (P:Zf ℕ):Zf (Zf ℕ) :=(((Icc 1 N).erase c).powersetCard 2).filter (fun e=>(e∩P).Nonempty)
lemma Wc (N c:ℕ) (hc:c∈Icc 1 N) (P:Zf ℕ)
  (hP:P⊆(Icc 1 N).erase c) :
  ((Qj N c P).card:ℝ)≤(P.card:ℝ)*(N:ℝ)-(P.card:ℝ)^2/2:=by
 set U:=(Icc 1 N).erase c
 have hUcard:U.card=N-1:=by rw[card_erase_of_mem hc,Nat.card_Icc];simp
 set V:=U \ P
 have hVcard:V.card+P.card=N-1:=by have h1:V.card+P.card=U.card:=Yb hP;omega
 let E1:=P.powersetCard 2
 let E2:=(P ×ˢ V).image (fun z=>({z.1,z.2}:Zf ℕ))
 have hsub:Qj N c P⊆E1∪E2:=by
  intro e he;obtain⟨heU,⟨p,hp⟩⟩:=Za.mp he;obtain⟨heUsub,he2⟩:=Zz.mp heU;obtain⟨hpe,hpP⟩:=Zn.mp hp
  have her1:(e.erase p).card=1:=by rw[card_erase_of_mem hpe,he2]
  obtain⟨x,hx⟩:=card_eq_one.mp her1
  have hxe:x∈e:=(Zw.mp (by rw[hx];exact mem_singleton_self x)).2
  have hne:x≠p:=(Zw.mp (by rw[hx];exact mem_singleton_self x)).1
  have heeq:e={p,x}:=by
   ext z;constructor
   ·intro hz;by_cases hzp:z=p
    ·simp[hzp]
    ·have:z∈e.erase p:=Zw.mpr ⟨hzp,hz⟩
     rw[hx,Zj] at this;simp[this]
   ·intro hz;simp only[Zx,Zj] at hz
    rcases hz with rfl|rfl <;> assumption
  by_cases hxP:x∈P
  ·refine Ze _ (Zz.mpr ⟨?_,he2⟩)
   rw[heeq];intro z hz;simp only[Zx,Zj] at hz
   rcases hz with rfl|rfl <;> assumption
  ·refine Zg _ (Zi.mpr ⟨(p,x),Zh.mpr ⟨hpP,Ye.mpr ⟨heUsub hxe,hxP⟩⟩,heeq.symm⟩)
 have hE1:2*E1.card=P.card*(P.card-1):=by rw[card_powersetCard,Nat.choose_two_right];exact Nat.mul_div_cancel' (Nat.even_mul_pred_self P.card).two_dvd
 have hE2:E2.card≤ P.card*V.card:=card_image_le.trans (by rw[card_product])
 have htot:2*(Qj N c P).card≤ P.card*(P.card-1)+2*(P.card*V.card):=by have h1:=(Zm hsub).trans (Yh E1 E2);omega
 have htotR:2*((Qj N c P).card:ℝ) ≤(P.card:ℝ)*((P.card:ℝ)-1)+2*((P.card:ℝ)*(V.card:ℝ)):=by
  have hcast:2*((Qj N c P).card:ℝ) ≤(P.card:ℝ)*((P.card-1:ℕ):ℝ)+2*((P.card:ℝ)*(V.card:ℝ)):=by exact_mod_cast htot
  rcases Nat.eq_zero_or_pos P.card with h0|hpos
  ·rw[h0] at hcast ⊢;simp at hcast ⊢;linarith
  ·rw[Nat.cast_sub hpos,Nat.cast_one] at hcast;exact hcast
 have hVN:(V.card:ℝ)+(P.card:ℝ)≤(N:ℝ):=by
  have:V.card+P.card≤ N:=by omega
  exact_mod_cast this
 nlinarith[Nat.cast_nonneg (α:=ℝ) P.card]
lemma Qq {N c:ℕ} {P:Zf ℕ} {Sc:Zf (Zf ℕ)}
  (hSc:Zt N Sc) (hc_all:∀ S∈Sc,c∈S)
  {Forbid:Zf (Zf ℕ)} (hF_sub:Forbid⊆Qj N c P)
  (hF_disj:∀ S∈Sc,Disjoint (Qs c S) Forbid) :
  (Qa c P Sc).card+Forbid.card≤(Qj N c P).card:=by
 classical
 have hch:∀ S∈Qa c P Sc,∃ e∈Qs c S,(e∩P).Nonempty:=fun S hS =>
  ((Qp c P Sc S).mp hS).2
 let pick:Zf ℕ->Zf ℕ:=fun S=>if hS:S∈Qa c P Sc then (hch S hS).choose else ∅
 have hpick:∀ S∈Qa c P Sc,pick S∈Qs c S/\(pick S∩P).Nonempty:=by intro S hS;simpa only [pick,dif_pos hS] using (hch S hS).choose_spec
 have hinj:Set.InjOn pick ((Qa c P Sc):Set (Zf ℕ)):=by intro S hS T hT heq;by_contra hST;have hS':=Zc.mp hS;have hT':=Zc.mp hT;have hSSc:=((Qp c P Sc S).mp hS').1;have hTSc:=((Qp c P Sc T).mp hT').1;have hdisj:=W6 hSc hSSc hTSc hST (hc_all T hTSc);exact (Zk.mp hdisj) (hpick S hS').1 (heq ▸ (hpick T hT').1)
 have hsub_img:(Qa c P Sc).image pick⊆Qj N c P:=by intro e he;obtain⟨S,hS,rfl⟩:=Zi.mp he;have hSSc:=((Qp c P Sc S).mp hS).1;have hsubS:S⊆Icc 1 N:=Zy.mp (hSc.1 hSSc);exact Za.mpr ⟨Wd hsubS (hpick S hS).1,(hpick S hS).2⟩
 have hdisj_img:Disjoint ((Qa c P Sc).image pick) Forbid:=by rw[Zk];intro e heI heF;obtain⟨S,hS,rfl⟩:=Zi.mp heI;have hSSc:=((Qp c P Sc S).mp hS).1;exact Zk.mp (hF_disj S hSSc) (hpick S hS).1 heF
 calc (Qa c P Sc).card+Forbid.card
     = ((Qa c P Sc).image pick).card+Forbid.card:=by rw[card_image_of_injOn hinj]
   _=(((Qa c P Sc).image pick)∪Forbid).card:=(Zq hdisj_img).symm
   _≤(Qj N c P).card:=Zm (Zu hsub_img hF_sub)
lemma V9 (N c:ℕ) (Sc:Zf (Zf ℕ)) (P:Zf ℕ)
  (hSc:Zt N Sc)
  (hnonAP:∀ S∈Sc,¬ IsAP S)
  (hc_all:∀ S∈Sc,c∈S)
  (hP_sub:P⊆(Icc 1 N).erase c)
  (hP_hit:∀ S∈Sc,(S∩P).Nonempty) :
  (Sc \ Qa c P Sc).card≤8*∑ L∈Icc 1 N,L.divisors.card^2:=by
 classical
 set E:=Sc \ Qa c P Sc
 let PoolA:Zf (Zf ℕ):=(Icc 1 N).biUnion (fun L =>
  L.divisors.biUnion (fun d₁=>L.divisors.biUnion (fun d₂ =>
   ({{c,c+d₁,c+d₂},{c,c+d₁,c-d₂},{c,c-d₁,c+d₂},{c,c-d₁,c-d₂}}:Zf (Zf ℕ)))))
 let PoolB:Zf (Zf ℕ):=(Icc 1 N).biUnion (fun M =>
  M.divisors.biUnion (fun d₁=>M.divisors.biUnion (fun d₂ =>
   ({{c,c+d₁,c+(M+d₂)},{c,c+d₁,c-(M+d₂)},{c,c-d₁,c+(M+d₂)},{c,c-d₁,c-(M+d₂)}}:Zf (Zf ℕ)))))
 have hPoolA:PoolA.card≤4*∑ L∈Icc 1 N,L.divisors.card^2:=by
  calc PoolA.card
      ≤ ∑ L∈Icc 1 N,(L.divisors.biUnion (fun d₁=>L.divisors.biUnion (fun d₂ =>
          ({{c,c+d₁,c+d₂},{c,c+d₁,c-d₂},{c,c-d₁,c+d₂},{c,c-d₁,c-d₂}}:Zf (Zf ℕ))))).card :=
        card_biUnion_le
    _≤∑ L∈Icc 1 N,4*L.divisors.card^2:=by
        refine Finset.sum_le_sum fun L _=>?_
        calc (L.divisors.biUnion (fun d₁=>L.divisors.biUnion (fun d₂ =>
                ({{c,c+d₁,c+d₂},{c,c+d₁,c-d₂},{c,c-d₁,c+d₂},{c,c-d₁,c-d₂}}:Zf (Zf ℕ))))).card
            ≤ ∑ d₁∈L.divisors,(L.divisors.biUnion (fun d₂ =>
                ({{c,c+d₁,c+d₂},{c,c+d₁,c-d₂},{c,c-d₁,c+d₂},{c,c-d₁,c-d₂}}:Zf (Zf ℕ)))).card :=
              card_biUnion_le
          _≤∑ d₁∈L.divisors,(4*L.divisors.card):=by
              refine Finset.sum_le_sum fun d₁ _=>?_
              calc (L.divisors.biUnion (fun d₂ =>
                      ({{c,c+d₁,c+d₂},{c,c+d₁,c-d₂},{c,c-d₁,c+d₂},{c,c-d₁,c-d₂}}:Zf (Zf ℕ)))).card
                  ≤ ∑ d₂∈L.divisors,({{c,c+d₁,c+d₂},{c,c+d₁,c-d₂},{c,c-d₁,c+d₂},{c,c-d₁,c-d₂}}:Zf (Zf ℕ)).card :=card_biUnion_le
                _≤∑ _d₂∈L.divisors,4:=by
                    refine Finset.sum_le_sum fun _ _=>?_
                    exact (card_insert_le _ _).trans (Nat.add_le_add_right
                      ((card_insert_le _ _).trans (Nat.add_le_add_right
                        ((card_insert_le _ _).trans (by simp)) 1)) 1)
                _=4*L.divisors.card:=by rw[Finset.sum_const,smul_eq_mul,mul_comm]
          _=4*L.divisors.card^2:=by rw[Finset.sum_const,smul_eq_mul];ring
    _=4*∑ L∈Icc 1 N,L.divisors.card^2:=by rw[Finset.mul_sum]
 have hPoolB:PoolB.card≤4*∑ M∈Icc 1 N,M.divisors.card^2:=by
  calc PoolB.card
      ≤ ∑ M∈Icc 1 N,(M.divisors.biUnion (fun d₁=>M.divisors.biUnion (fun d₂ =>
          ({{c,c+d₁,c+(M+d₂)},{c,c+d₁,c-(M+d₂)},{c,c-d₁,c+(M+d₂)},{c,c-d₁,c-(M+d₂)}}:Zf (Zf ℕ))))).card :=
        card_biUnion_le
    _≤∑ M∈Icc 1 N,4*M.divisors.card^2:=by
        refine Finset.sum_le_sum fun M _=>?_
        calc (M.divisors.biUnion (fun d₁=>M.divisors.biUnion (fun d₂ =>
                ({{c,c+d₁,c+(M+d₂)},{c,c+d₁,c-(M+d₂)},{c,c-d₁,c+(M+d₂)},{c,c-d₁,c-(M+d₂)}}:Zf (Zf ℕ))))).card
            ≤ ∑ d₁∈M.divisors,(M.divisors.biUnion (fun d₂ =>
                ({{c,c+d₁,c+(M+d₂)},{c,c+d₁,c-(M+d₂)},{c,c-d₁,c+(M+d₂)},{c,c-d₁,c-(M+d₂)}}:Zf (Zf ℕ)))).card :=
              card_biUnion_le
          _≤∑ d₁∈M.divisors,(4*M.divisors.card):=by
              refine Finset.sum_le_sum fun d₁ _=>?_
              calc (M.divisors.biUnion (fun d₂ =>
                      ({{c,c+d₁,c+(M+d₂)},{c,c+d₁,c-(M+d₂)},{c,c-d₁,c+(M+d₂)},{c,c-d₁,c-(M+d₂)}}:Zf (Zf ℕ)))).card
                  ≤ ∑ d₂∈M.divisors,({{c,c+d₁,c+(M+d₂)},{c,c+d₁,c-(M+d₂)},{c,c-d₁,c+(M+d₂)},{c,c-d₁,c-(M+d₂)}}:Zf (Zf ℕ)).card :=card_biUnion_le
                _≤∑ _d₂∈M.divisors,4:=by
                    refine Finset.sum_le_sum fun _ _=>?_
                    exact (card_insert_le _ _).trans (Nat.add_le_add_right
                      ((card_insert_le _ _).trans (Nat.add_le_add_right
                        ((card_insert_le _ _).trans (by simp)) 1)) 1)
                _=4*M.divisors.card:=by rw[Finset.sum_const,smul_eq_mul,mul_comm]
          _=4*M.divisors.card^2:=by rw[Finset.sum_const,smul_eq_mul];ring
    _=4*∑ M∈Icc 1 N,M.divisors.card^2:=by rw[Finset.mul_sum]
 have hex_bad:∀ S∈E,∃ t∈Qb S,t∈PoolA∪PoolB:=by
  intro S hSE;obtain⟨hSSc,hnotH⟩:=Ye.mp hSE;have hsubS:S⊆Icc 1 N:=Zy.mp (hSc.1 hSSc);have hcS:c∈S:=hc_all S hSSc;have hnotAP:¬ IsAP S:=hnonAP S hSSc;have h3:3≤ S.card:=Wk ⟨c,hcS⟩ hnotAP
  have hno_hit:∀ x p:ℕ,x∈S->p∈S∩P->x≠c->x≠p->¬ Qk S {c,x,p}:=by
   intro x p hxS hpSP hxc hxp hbad;apply hnotH
   refine (Qp c P Sc S).mpr ⟨hSSc,{x,p},?_,⟨p,Zn.mpr ⟨by simp,(Zn.mp hpSP).2⟩⟩⟩
   have hpc:p≠c:=(Zw.mp (hP_sub (Zn.mp hpSP).2)).1;rw[Wm]
   refine⟨by simp[hxc.symm,hpc.symm],?_,hbad⟩
   rw[card_insert_of_notMem (Finset.notMem_singleton.mpr hxp),card_singleton]
  obtain⟨p,hpSP⟩:=hP_hit S hSSc;obtain⟨hpS,hpP⟩:=Zn.mp hpSP;have hpc:p≠c:=(Zw.mp (hP_sub hpP)).1
  have hne_er:(S.erase c).Nonempty:=card_pos.mp (by rw[card_erase_of_mem hcS];omega)
  obtain⟨x₁,hx₁_er,hx₁_min⟩:=exists_min_image (S.erase c) (fun x=>max x c-min x c) hne_er
  obtain⟨hne_x1c,hx₁S⟩:=Zw.mp hx₁_er;set d₁:=max x₁ c-min x₁ c
  have hd₁_pos:0< d₁:=by
   rcases lt_or_gt_of_ne hne_x1c with hlt|hgt
   ·dsimp only[d₁];rw[Yi hlt.le,Yl hlt.le];omega
   ·dsimp only[d₁];rw[Yk hgt.le,Yj hgt.le];omega
  have hx₁_eq:x₁=c+d₁\/x₁=c-d₁:=by
   rcases lt_or_gt_of_ne hne_x1c with hlt|hgt
   ·right;dsimp only[d₁];rw[Yi hlt.le,Yl hlt.le];omega
   ·left;dsimp only[d₁];rw[Yk hgt.le,Yj hgt.le];omega
  have hadj:∀ w∈S,¬ (min c x₁< w/\w< max c x₁):=by
   intro w hwS hbtw
   have hne_wc:w≠c:=by
    rcases lt_or_gt_of_ne hne_x1c with hlt|hgt
    ·rw[Yj hlt.le,Yk hlt.le] at hbtw;omega
    ·rw[Yl hgt.le,Yi hgt.le] at hbtw;omega
   have hle:=hx₁_min w (Zw.mpr ⟨hne_wc,hwS⟩);dsimp only[d₁] at hle
   rcases lt_or_gt_of_ne hne_x1c with hlt|hgt
   ·rw[Yj hlt.le,Yk hlt.le] at hbtw
    rw[Yi hlt.le,Yl hlt.le,Yi (le_of_lt hbtw.2),Yl (le_of_lt hbtw.2)] at hle;omega
   ·rw[Yl hgt.le,Yi hgt.le] at hbtw
    rw[Yk hgt.le,Yj hgt.le,Yk (le_of_lt hbtw.1),Yj (le_of_lt hbtw.1)] at hle;omega
  set Lpc:=max p c-min p c
  have hLpc_mem:Lpc∈Icc 1 N:=by
   have h1:=Zb.mp (hsubS hpS);have h2:=Zb.mp (hsubS hcS)
   refine Zb.mpr ⟨?_,?_⟩
   ·rcases lt_or_gt_of_ne hpc with hlt|hgt
    ·dsimp only[Lpc];rw[Yi hlt.le,Yl hlt.le];omega
    ·dsimp only[Lpc];rw[Yk hgt.le,Yj hgt.le];omega
   ·rcases le_total p c with hle|hge
    ·dsimp only[Lpc];rw[Yi hle,Yl hle];omega
    ·dsimp only[Lpc];rw[Yk hge,Yj hge];omega
  have hp_in_run:p∈Qf S c d₁/\d₁ ∣ Lpc:=by
   by_cases hpx:p=x₁
   ·subst hpx
    refine⟨?_,dvd_refl _⟩
    rw[Qu]
    refine⟨hx₁S,?_,fun w hw1 hw2 hwmod=>?_⟩
    ·rcases lt_or_gt_of_ne hne_x1c with hlt|hgt
     ·have:d₁=c-p:=by dsimp only[d₁];rw[Yi hlt.le,Yl hlt.le]
      exact (Nat.modEq_iff_dvd' hlt.le).mpr ⟨1,by omega⟩
     ·have:d₁=p-c:=by dsimp only[d₁];rw[Yk hgt.le,Yj hgt.le]
      exact ((Nat.modEq_iff_dvd' hgt.le).mpr ⟨1,by omega⟩).symm
    ·rcases lt_or_gt_of_ne hne_x1c with hlt|hgt
     ·have hd1:d₁=c-p:=by dsimp only[d₁];rw[Yi hlt.le,Yl hlt.le]
      rw[Yj hlt.le] at hw1;rw[Yk hlt.le] at hw2
      rcases eq_or_lt_of_le hw1 with rfl|h1;· exact hx₁S
      rcases eq_or_lt_of_le hw2 with rfl|h2;· exact hcS
      exfalso;have:=Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' hw2).mp hwmod);omega
     ·have hd1:d₁=p-c:=by dsimp only[d₁];rw[Yk hgt.le,Yj hgt.le]
      rw[Yl hgt.le] at hw1;rw[Yi hgt.le] at hw2
      rcases eq_or_lt_of_le hw1 with rfl|h1;· exact hcS
      rcases eq_or_lt_of_le hw2 with rfl|h2;· exact hx₁S
      exfalso;have:=Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' hw1).mp hwmod.symm);omega
   ·have hnb:=hno_hit x₁ p hx₁S hpSP hne_x1c (Ne.symm hpx)
    have hc3:({c,x₁,p}:Zf ℕ).card=3:=by
     rw[card_insert_of_notMem,card_insert_of_notMem,card_singleton]
     ·exact Finset.notMem_singleton.mpr (Ne.symm hpx)
     ·simp[hne_x1c.symm,hpc.symm]
    have hsub3:({c,x₁,p}:Zf ℕ)⊆S:=by
     intro z hz;simp only[Zx,Zj] at hz
     rcases hz with rfl|rfl|rfl <;> assumption
    unfold Qk at hnb;push Not at hnb;obtain⟨A,⟨aA,δ,kA,hkA,hdA,hAeq⟩,hAS,htA⟩:=hnb hc3 hsub3
    have hcA:c∈A:=htA (by simp)
    have hx₁A:x₁∈A:=htA (by simp)
    have hpA:p∈A:=htA (by simp)
    have hkA2:2≤ kA:=by
     have:3≤ A.card:=by rw[←hc3];exact Zm htA
     rw[Qo hkA hdA hAeq] at this;omega
    have hδ_pos:0<δ:=hdA (by omega)
    obtain⟨ic,hic,hic_eq⟩:=(hAeq c).mp hcA;obtain⟨ix,hix,hix_eq⟩:=(hAeq x₁).mp hx₁A;obtain⟨ip,hip,hip_eq⟩:=(hAeq p).mp hpA
    have hδ_eq:δ=d₁:=by
     have hδ_dvd:δ ∣ d₁:=by
      rcases lt_or_gt_of_ne hne_x1c with hlt|hgt
      ·have hidx:ix< ic:=Nat.lt_of_mul_lt_mul_right (by omega:ix*δ< ic*δ)
       dsimp only[d₁];rw[Yi hlt.le,Yl hlt.le]
       refine⟨ic-ix,?_⟩
       rw[hic_eq,hix_eq];have:aA+ic*δ-(aA+ix*δ)=(ic-ix)*δ:=by rw[Nat.sub_mul];omega
       rw[this,mul_comm]
      ·have hidx:ic< ix:=Nat.lt_of_mul_lt_mul_right (by omega:ic*δ< ix*δ)
       dsimp only[d₁];rw[Yk hgt.le,Yj hgt.le]
       refine⟨ix-ic,?_⟩
       rw[hic_eq,hix_eq];have:aA+ix*δ-(aA+ic*δ)=(ix-ic)*δ:=by rw[Nat.sub_mul];omega
       rw[this,mul_comm]
     have hδ_le:δ≤ d₁:=Nat.le_of_dvd hd₁_pos hδ_dvd
     rcases lt_or_eq_of_le hδ_le with hlt_δ|heq_δ
     ·exfalso
      rcases lt_or_gt_of_ne hne_x1c with hlt|hgt
      ·have hidx:ix< ic:=Nat.lt_of_mul_lt_mul_right (by omega:ix*δ< ic*δ)
       have hwA:aA+(ix+1)*δ∈A:=(hAeq _).mpr ⟨ix+1,by omega,rfl⟩
       have hstep:aA+(ix+1)*δ=x₁+δ:=by rw[hix_eq];ring
       have hbtw:min c x₁< x₁+δ/\x₁+δ< max c x₁:=by
        rw[Yj hlt.le,Yk hlt.le]
        have:d₁=c-x₁:=by dsimp only[d₁];rw[Yi hlt.le,Yl hlt.le]
        omega
       exact hadj (x₁+δ) (hstep ▸ hAS hwA) hbtw
      ·have hidx:ic< ix:=Nat.lt_of_mul_lt_mul_right (by omega:ic*δ< ix*δ)
       have hwA:aA+(ic+1)*δ∈A:=(hAeq _).mpr ⟨ic+1,by omega,rfl⟩
       have hstep:aA+(ic+1)*δ=c+δ:=by rw[hic_eq];ring
       have hbtw:min c x₁< c+δ/\c+δ< max c x₁:=by
        rw[Yl hgt.le,Yi hgt.le]
        have:d₁=x₁-c:=by dsimp only[d₁];rw[Yk hgt.le,Yj hgt.le]
        omega
       exact hadj (c+δ) (hstep ▸ hAS hwA) hbtw
     ·exact heq_δ
    subst hδ_eq
    refine⟨Qv hAS hd₁_pos hAeq hcA hpA,?_⟩
    rcases lt_or_gt_of_ne hpc with hlt|hgt
    ·have hidx:ip< ic:=Nat.lt_of_mul_lt_mul_right (by omega:ip*d₁< ic*d₁)
     dsimp only[Lpc];rw[Yi hlt.le,Yl hlt.le]
     refine⟨ic-ip,?_⟩
     rw[hic_eq,hip_eq];have:aA+ic*d₁-(aA+ip*d₁)=(ic-ip)*d₁:=by rw[Nat.sub_mul];omega
     rw[this,mul_comm]
    ·have hidx:ic< ip:=Nat.lt_of_mul_lt_mul_right (by omega:ic*d₁< ip*d₁)
     dsimp only[Lpc];rw[Yk hgt.le,Yj hgt.le]
     refine⟨ip-ic,?_⟩
     rw[hic_eq,hip_eq];have:aA+ip*d₁-(aA+ic*d₁)=(ip-ic)*d₁:=by rw[Nat.sub_mul];omega
     rw[this,mul_comm]
  have hne_sdiff:(S \ Qf S c d₁).Nonempty:=by by_contra hemp;rw[not_nonempty_iff_eq_empty,sdiff_eq_empty_iff_subset] at hemp;exact hnotAP ((Finset.Subset.antisymm hemp (Qz S c d₁)) ▸ Wh hd₁_pos hcS)
  obtain⟨y,hy_sd,hy_min⟩:=exists_min_image (S \ Qf S c d₁) (fun z=>max z c-min z c) hne_sdiff
  obtain⟨hyS,hyR⟩:=Ye.mp hy_sd
  have hne_yc:y≠c:=fun h=>hyR (h ▸ Q4 hcS d₁)
  have hne_yp:y≠p:=fun h=>hyR (h ▸ hp_in_run.1)
  have hd₁_sym:max c x₁-min c x₁=d₁:=by rw[max_comm,min_comm]
  have hbad_cxy:Qk S {c,x₁,y} :=Wp hcS hx₁S hyS hne_x1c.symm hadj (hd₁_sym.symm ▸ hyR);have hnb_y:=hno_hit y p hyS hpSP hne_yc hne_yp
  have hc3_y:({c,y,p}:Zf ℕ).card=3:=by
   rw[card_insert_of_notMem,card_insert_of_notMem,card_singleton]
   ·exact Finset.notMem_singleton.mpr hne_yp
   ·simp[hne_yc.symm,hpc.symm]
  have hsub3_y:({c,y,p}:Zf ℕ)⊆S:=by
   intro z hz;simp only[Zx,Zj] at hz
   rcases hz with rfl|rfl|rfl <;> assumption
  unfold Qk at hnb_y;push Not at hnb_y;obtain⟨B,⟨aB,d₂,kB,hkB,hdB,hBeq⟩,hBS,htB⟩:=hnb_y hc3_y hsub3_y
  have hcB:c∈B:=htB (by simp)
  have hyB:y∈B:=htB (by simp)
  have hpB:p∈B:=htB (by simp)
  have hkB2:2≤ kB:=by
   have:3≤ B.card:=by rw[←hc3_y];exact Zm htB
   rw[Qo hkB hdB hBeq] at this;omega
  have hd₂_pos:0< d₂:=hdB (by omega)
  obtain⟨ic,hic,hic_eq⟩:=(hBeq c).mp hcB;obtain⟨iy,hiy,hiy_eq⟩:=(hBeq y).mp hyB;obtain⟨ip,hip,hip_eq⟩:=(hBeq p).mp hpB
  have hd₂_Lpc:d₂ ∣ Lpc:=by
   rcases lt_or_gt_of_ne hpc with hlt|hgt
   ·have hidx:ip< ic:=Nat.lt_of_mul_lt_mul_right (by omega:ip*d₂< ic*d₂)
    dsimp only[Lpc];rw[Yi hlt.le,Yl hlt.le]
    refine⟨ic-ip,?_⟩
    rw[hic_eq,hip_eq];have:aB+ic*d₂-(aB+ip*d₂)=(ic-ip)*d₂:=by rw[Nat.sub_mul];omega
    rw[this,mul_comm]
   ·have hidx:ic< ip:=Nat.lt_of_mul_lt_mul_right (by omega:ic*d₂< ip*d₂)
    dsimp only[Lpc];rw[Yk hgt.le,Yj hgt.le]
    refine⟨ip-ic,?_⟩
    rw[hic_eq,hip_eq];have:aB+ip*d₂-(aB+ic*d₂)=(ip-ic)*d₂:=by rw[Nat.sub_mul];omega
    rw[this,mul_comm]
  set y':=if c< y then aB+(iy-1)*d₂ else aB+(iy+1)*d₂
  have hy'_props:y'∈B/\(c< y->y=y'+d₂/\c≤ y')/\(y< c->y'=y+d₂/\y'≤ c):=by
   rcases lt_or_gt_of_ne hne_yc with hlt|hgt
   ·have hidx:iy< ic:=Nat.lt_of_mul_lt_mul_right (by omega:iy*d₂< ic*d₂)
    have hy'eq:y'=aB+(iy+1)*d₂:=if_neg (by omega)
    refine⟨hy'eq ▸ (hBeq _).mpr ⟨iy+1,by omega,rfl⟩,fun h=>by omega,fun _=>?_⟩
    have hstep:y'=y+d₂:=by rw[hy'eq,hiy_eq];ring
    have hle:y'≤ c:=by
     rw[hy'eq,hic_eq];exact Nat.add_le_add_left (Yc d₂ (by omega)) aB
    exact⟨hstep,hle⟩
   ·have hidx:ic< iy:=Nat.lt_of_mul_lt_mul_right (by omega:ic*d₂< iy*d₂)
    have hy'eq:y'=aB+(iy-1)*d₂:=if_pos hgt
    refine⟨hy'eq ▸ (hBeq _).mpr ⟨iy-1,by omega,rfl⟩,fun _=>?_,fun h=>by omega⟩
    have hstep:y=y'+d₂:=by
     rw[hy'eq,hiy_eq]
     obtain⟨t,ht⟩:∃ t,iy=t+1:=⟨iy-1,by omega⟩
     rw[ht];simp only[Nat.add_sub_cancel];ring
    have hle:c≤ y':=by
     rw[hy'eq,hic_eq];exact Nat.add_le_add_left (Yc d₂ (by omega)) aB
    exact⟨hstep,hle⟩
  have hy'R:y'∈Qf S c d₁:=by
   by_contra hnotR;have hle:=hy_min y' (Ye.mpr ⟨hBS hy'_props.1,hnotR⟩)
   rcases lt_or_gt_of_ne hne_yc with hlt|hgt
   ·obtain⟨hstep,hle_c⟩:=hy'_props.2.2 hlt
    rw[Yi hlt.le,Yl hlt.le,Yi hle_c,Yl hle_c] at hle;omega
   ·obtain⟨hstep,hle_c⟩:=hy'_props.2.1 hgt
    rw[Yk hgt.le,Yj hgt.le,Yk hle_c,Yj hle_c] at hle;omega
  refine⟨{c,x₁,y},(Qh S _).mpr hbad_cxy,?_⟩
  by_cases hy'c:y'=c
  ·
   refine Ze _ ?_
   set L':=Nat.lcm d₁ d₂;have hL'_dvd:L' ∣ Lpc:=Nat.lcm_dvd hp_in_run.2 hd₂_Lpc;have hL'_pos:0< L':=Nat.lcm_pos hd₁_pos hd₂_pos;have hL'_le:L'≤ N:=(Nat.le_of_dvd (Zb.mp hLpc_mem).1 hL'_dvd).trans (Zb.mp hLpc_mem).2
   have hd₁_div:d₁∈L'.divisors:=Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_left d₁ d₂,by omega⟩
   have hd₂_div:d₂∈L'.divisors:=Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_right d₁ d₂,by omega⟩
   have hy_eq:y=c+d₂\/y=c-d₂:=by
    rcases lt_or_gt_of_ne hne_yc with hlt|hgt
    ·right;have:=(hy'_props.2.2 hlt).1;omega
    ·left;have:=(hy'_props.2.1 hgt).1;omega
   refine mem_biUnion.mpr ⟨L',Zb.mpr ⟨hL'_pos,hL'_le⟩,mem_biUnion.mpr ⟨d₁,hd₁_div,mem_biUnion.mpr ⟨d₂,hd₂_div,?_⟩⟩⟩
   rcases hx₁_eq with hx₁_eq|hx₁_eq <;> rcases hy_eq with hy_eq|hy_eq <;> simp[hx₁_eq,hy_eq]
  ·
   refine Zg _ ?_
   set M:=max y' c-min y' c
   have hM_mem:M∈Icc 1 N:=by
    have h1:=Zb.mp (hsubS (hBS hy'_props.1));have h2:=Zb.mp (hsubS hcS)
    refine Zb.mpr ⟨?_,?_⟩
    ·rcases lt_or_gt_of_ne hy'c with hlt|hgt
     ·dsimp only[M];rw[Yi hlt.le,Yl hlt.le];omega
     ·dsimp only[M];rw[Yk hgt.le,Yj hgt.le];omega
    ·rcases le_total y' c with hle|hge
     ·dsimp only[M];rw[Yi hle,Yl hle];omega
     ·dsimp only[M];rw[Yk hge,Yj hge];omega
   have hM_pos:0< M:=(Zb.mp hM_mem).1
   have hd₁_M:d₁∈M.divisors:=by
    refine Nat.mem_divisors.mpr ⟨?_,by omega⟩
    have hmod:=((Qu S c d₁ y').mp hy'R).2.1
    rcases lt_or_gt_of_ne hy'c with hlt|hgt
    ·dsimp only[M];rw[Yi hlt.le,Yl hlt.le]
     exact (Nat.modEq_iff_dvd' hlt.le).mp hmod
    ·dsimp only[M];rw[Yk hgt.le,Yj hgt.le]
     exact (Nat.modEq_iff_dvd' hgt.le).mp hmod.symm
   have hd₂_M:d₂∈M.divisors:=by
    refine Nat.mem_divisors.mpr ⟨?_,by omega⟩
    obtain⟨iy',-,hiy'_eq⟩:=(hBeq y').mp hy'_props.1
    rcases lt_or_gt_of_ne hy'c with hlt|hgt
    ·have hidx:iy'< ic:=Nat.lt_of_mul_lt_mul_right (by omega:iy'*d₂< ic*d₂)
     dsimp only[M];rw[Yi hlt.le,Yl hlt.le]
     refine⟨ic-iy',?_⟩
     rw[hic_eq,hiy'_eq];have:aB+ic*d₂-(aB+iy'*d₂)=(ic-iy')*d₂:=by rw[Nat.sub_mul];omega
     rw[this,mul_comm]
    ·have hidx:ic< iy':=Nat.lt_of_mul_lt_mul_right (by omega:ic*d₂< iy'*d₂)
     dsimp only[M];rw[Yk hgt.le,Yj hgt.le]
     refine⟨iy'-ic,?_⟩
     rw[hic_eq,hiy'_eq];have:aB+iy'*d₂-(aB+ic*d₂)=(iy'-ic)*d₂:=by rw[Nat.sub_mul];omega
     rw[this,mul_comm]
   have hy_eq:y=c+(M+d₂)\/y=c-(M+d₂):=by
    rcases lt_or_gt_of_ne hne_yc with hlt|hgt
    ·right
     obtain⟨hstep,hle_c⟩:=hy'_props.2.2 hlt
     have hM_eq:M=c-y':=by dsimp only[M];rw[Yi hle_c,Yl hle_c]
     omega
    ·left
     obtain⟨hstep,hle_c⟩:=hy'_props.2.1 hgt
     have hM_eq:M=y'-c:=by dsimp only[M];rw[Yk hle_c,Yj hle_c]
     omega
   refine mem_biUnion.mpr ⟨M,hM_mem,mem_biUnion.mpr ⟨d₁,hd₁_M,mem_biUnion.mpr ⟨d₂,hd₂_M,?_⟩⟩⟩
   rcases hx₁_eq with hx₁_eq|hx₁_eq <;> rcases hy_eq with hy_eq|hy_eq <;> simp[hx₁_eq,hy_eq]
 let pickT:Zf ℕ->Zf ℕ:=fun S=>if hS:S∈E then (hex_bad S hS).choose else ∅
 have hpickT:∀ S∈E,pickT S∈Qb S/\pickT S∈PoolA∪PoolB:=by intro S hS;simpa only [pickT,dif_pos hS] using (hex_bad S hS).choose_spec
 have hinj:Set.InjOn pickT (E:Set (Zf ℕ)):=by
  intro S hS T hT heq;by_contra hST;have hS':=Zc.mp hS;have hT':=Zc.mp hT;have hSSc:=(Ye.mp hS').1;have hTSc:=(Ye.mp hT').1
  exact We hSc hSSc hTSc hST
   ((Qh S _).mp (hpickT S hS').1)
   ((Qh T _).mp (heq ▸ (hpickT T hT').1)).2.1
 have hmaps:Set.MapsTo pickT (E:Set (Zf ℕ)) ((PoolA∪PoolB:Zf (Zf ℕ)):Set (Zf ℕ)) :=fun S hS=>Zc.mpr (hpickT S (Zc.mp hS)).2
 calc E.card≤(PoolA∪PoolB).card:=card_le_card_of_injOn pickT hmaps hinj
   _≤ PoolA.card+PoolB.card:=Yh PoolA PoolB
   _≤8*∑ L∈Icc 1 N,L.divisors.card^2:=by omega

end Szabo272
