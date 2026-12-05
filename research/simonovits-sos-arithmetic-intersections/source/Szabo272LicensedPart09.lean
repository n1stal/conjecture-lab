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
public import Szabo272LicensedPart08

@[expose] public section
namespace Szabo272
open Finset Filter Asymptotics
open Real (log)
lemma Wy (r:ℕ) (hr:10≤ r)
  (P:Zf ℕ) (hP:P⊆Icc 2 (r-1))
  (res:ℕ->ℕ) :
  (((range r ×ˢ range r).filter (fun z =>
   z.1< z.2/\∃ p∈P,z.1 % p=res p/\z.2 % p=res p)).card:ℝ) ≤
   (3/8:ℝ)*(r:ℝ)^2+(r:ℝ)*(log (r:ℝ)+2):=by
 set Bad:=(range r ×ˢ range r).filter (fun z =>
  z.1< z.2/\∃ p∈P,z.1 % p=res p/\z.2 % p=res p)
 have hsub:Bad⊆P.biUnion (fun p =>
   (range r ×ˢ range r).filter (fun z=>z.1< z.2/\z.1 % p=res p/\z.2 % p=res p)):=by
  intro z hz;obtain⟨hzR,hlt,p,hp,h1,h2⟩:=Za.mp hz;exact mem_biUnion.mpr ⟨p,hp,Za.mpr ⟨hzR,hlt,h1,h2⟩⟩
 have hper_p:∀ p∈P,((((range r ×ˢ range r).filter
    (fun z=>z.1< z.2/\z.1 % p=res p/\z.2 % p=res p)).card:ℝ)) ≤
    (r:ℝ)^2/(2*(p:ℝ)^2)+(r:ℝ)/(2*(p:ℝ)):=by
  intro p hp;have hp2:2≤ p:=(Zb.mp (hP hp)).1
  set C:=(range r).filter (fun x=>x % p=res p)
  have hC_card:C.card≤ r/p+1:=by
   have hinj:Set.InjOn (fun x=>x/p) (C:Set ℕ):=by intro x hx y hy hxy;dsimp only at hxy;have hm1:=(Za.mp (Zc.mp hx)).2;have hm2:=(Za.mp (Zc.mp hy)).2;have e1:=Nat.div_add_mod x p;have e2:=Nat.div_add_mod y p;rw[hxy,hm1,←hm2] at e1;omega
   have hmaps:Set.MapsTo (fun x=>x/p) (C:Set ℕ) ((range (r/p+1):Zf ℕ):Set ℕ):=by
    intro x hx;have hxr:=mem_range.mp (Za.mp (Zc.mp hx)).1
    exact Zc.mpr (mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega:x≤ r))))
   exact (card_le_card_of_injOn _ hmaps hinj).trans (by rw[card_range])
  set Tri:=(range r ×ˢ range r).filter (fun z=>z.1< z.2/\z.1 % p=res p/\z.2 % p=res p)
  have hsubC:Tri⊆(C ×ˢ C).filter (fun z=>z.1< z.2):=by
   intro z hz;obtain⟨hP',hlt,m1,m2⟩:=Za.mp hz;obtain⟨hx,hy⟩:=Zh.mp hP'
   exact Za.mpr ⟨Zh.mpr
    ⟨Za.mpr ⟨hx,m1⟩,Za.mpr ⟨hy,m2⟩⟩,hlt⟩
  have h2Tri:2*Tri.card≤ C.card*(C.card-1):=by
   calc 2*Tri.card≤2*((C ×ˢ C).filter (fun z=>z.1< z.2)).card :=
         Yd 2 (Zm hsubC)
     _=C.card*(C.card-1):=Xf C
  have h2Tri':2*Tri.card≤(r/p+1)*(r/p) :=h2Tri.trans (Nat.mul_le_mul hC_card (Nat.sub_le_of_le_add hC_card))
  have hR:2*(Tri.card:ℝ)≤((r:ℝ)/(p:ℝ)+1)*((r:ℝ)/(p:ℝ)):=by
   have hcast:2*(Tri.card:ℝ)≤(((r/p:ℕ):ℝ)+1)*((r/p:ℕ):ℝ):=by exact_mod_cast h2Tri'
   have hdiv:((r/p:ℕ):ℝ)≤(r:ℝ)/(p:ℝ):=Nat.cast_div_le;nlinarith[Nat.cast_nonneg (α:=ℝ) (r/p)]
  have halg:((r:ℝ)/(p:ℝ)+1)*((r:ℝ)/(p:ℝ)) =2*((r:ℝ)^2/(2*(p:ℝ)^2)+(r:ℝ)/(2*(p:ℝ))):=by ring
  linarith
 have hBad_sum:(Bad.card:ℝ)≤∑ p∈Icc 2 (r-1),((r:ℝ)^2/(2*(p:ℝ)^2)+(r:ℝ)/(2*(p:ℝ))):=by
  calc (Bad.card:ℝ)
      ≤ ∑ p∈P,((((range r ×ˢ range r).filter
          (fun z=>z.1< z.2/\z.1 % p=res p/\z.2 % p=res p)).card:ℝ)):=by
        exact_mod_cast (Zm hsub).trans card_biUnion_le
    _≤∑ p∈P,((r:ℝ)^2/(2*(p:ℝ)^2)+(r:ℝ)/(2*(p:ℝ))) :=
        Finset.sum_le_sum hper_p
    _≤∑ p∈Icc 2 (r-1),((r:ℝ)^2/(2*(p:ℝ)^2)+(r:ℝ)/(2*(p:ℝ))) :=
        sum_le_sum_of_subset_of_nonneg hP (fun _ _ _=>by positivity)
 have hsq_sum:∑ p∈Icc 2 (r-1),(1:ℝ)/(p:ℝ)^2≤3/4:=by
  have hdisj:Disjoint ({2}:Zf ℕ) (Icc 3 (r-1)):=by rw[Zk];intro p h1 h2;simp only[Zj] at h1;have:=(Zb.mp h2).1;omega
  have hsub2:Icc 2 (r-1)⊆({2}:Zf ℕ)∪Icc 3 (r-1):=by intro p hp;simp only[Zb,Zd,Zj] at hp ⊢;omega
  have htail:=Vc 2 (r-1) (by omega)
  calc ∑ p∈Icc 2 (r-1),(1:ℝ)/(p:ℝ)^2
      ≤ ∑ p∈({2}:Zf ℕ)∪Icc 3 (r-1),(1:ℝ)/(p:ℝ)^2 :=sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _=>by positivity)
    _=(1:ℝ)/(2:ℝ)^2+∑ p∈Icc 3 (r-1),(1:ℝ)/(p:ℝ)^2:=by
        rw[Finset.sum_union hdisj,Finset.sum_singleton];push_cast;rfl
    _≤3/4:=by norm_num at htail ⊢;linarith
 have hharm:∑ p∈Icc 2 (r-1),(1:ℝ)/(p:ℝ)≤ log (r:ℝ)+1:=by
  refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _=>by positivity)).trans
   (Q0 r (by omega))
  intro p hp;simp only[Zb] at hp ⊢;omega
 rw[Finset.sum_add_distrib] at hBad_sum
 have hf1:∑ p∈Icc 2 (r-1),(r:ℝ)^2/(2*(p:ℝ)^2) =((r:ℝ)^2/2)*∑ p∈Icc 2 (r-1),(1:ℝ)/(p:ℝ)^2:=by
  rw[Finset.mul_sum];refine Finset.sum_congr rfl fun p _=>?_;ring
 have hf2:∑ p∈Icc 2 (r-1),(r:ℝ)/(2*(p:ℝ)) =((r:ℝ)/2)*∑ p∈Icc 2 (r-1),(1:ℝ)/(p:ℝ):=by
  rw[Finset.mul_sum];refine Finset.sum_congr rfl fun p _=>?_;ring
 rw[hf1,hf2] at hBad_sum;have hr_nn:(0:ℝ)≤(r:ℝ):=Nat.cast_nonneg r
 have hlog_nn:0≤ log (r:ℝ):=Real.log_nonneg (by exact_mod_cast (by omega:1≤ r))
 nlinarith
lemma Vv {p₀ K i:ℕ} (hp₀:0< p₀) (hdvd:p₀ ∣ K+i) :i % p₀=(p₀-K % p₀) % p₀:=by
 have hsum0:(K+i) % p₀=0:=Nat.mod_eq_zero_of_dvd hdvd
 have h1:(K % p₀+i % p₀) % p₀=0:=by rwa[Nat.add_mod] at hsum0
 have h2:=Nat.mod_lt K hp₀;have h3:=Nat.mod_lt i hp₀
 rcases Nat.eq_zero_or_pos (K % p₀) with hK0|hKpos
 ·rw[hK0] at h1 ⊢
  simp only[Nat.sub_zero,Nat.mod_self,zero_add] at h1 ⊢;rw[Nat.mod_eq_of_lt h3] at h1;exact h1
 ·have hsum_eq:K % p₀+i % p₀=p₀:=by
   have hlt2:K % p₀+i % p₀<2*p₀:=by omega
   have hdiv:=Nat.div_add_mod (K % p₀+i % p₀) p₀;rw[h1,add_zero] at hdiv
   have hq1:(K % p₀+i % p₀)/p₀=1:=by
    rcases lt_trichotomy ((K % p₀+i % p₀)/p₀) 1 with hlt|heq|hgt
    ·rw[Nat.lt_one_iff.mp hlt,mul_zero] at hdiv;omega
    ·exact heq
    ·have:2*p₀≤ p₀*((K % p₀+i % p₀)/p₀):=by nlinarith
     omega
   rw[hq1,mul_one] at hdiv;exact hdiv.symm
  have hsub_lt:p₀-K % p₀< p₀:=Nat.sub_lt hp₀ hKpos;rw[Nat.mod_eq_of_lt hsub_lt];exact Nat.eq_sub_of_add_eq' hsum_eq
lemma X7 {S P:Zf ℕ} {a d p q w:ℕ}
  (hPS:P⊆S) (hPcard:P.card=p) (hPmax:∀ A⊆S,IsAP A->A.card≤ p)
  (hPeq:∀ x,x∈P↔∃ i< p,x=a+i*d)
  (hm:5100≤ S.card) (hq_def:q=S.card-p) (hq2:100*q< S.card)
  (hd_pos:0< d) (hwS:w∈S) (hwP:w∉P) (hmod:w % d=a % d) :
  S.card^2≤100*((Qb S).filter (fun t=>w∈t/\(t.erase w)⊆P)).card:=by
 set m:=S.card
 have hp_big:5049≤ p:=by omega
 set Q:=S \ P
 have hQcard:Q.card=q:=by have h1:Q.card+P.card=m:=Yb hPS;omega
 have hw_not_in_range:w< a\/a+p*d< w:=by
  by_contra h
  push Not at h
  have hdvd:d ∣ w-a:=(Nat.modEq_iff_dvd' h.1).mp hmod.symm;obtain⟨i,hi⟩:=hdvd
  have hwi:w=a+i*d:=by rw[Nat.mul_comm];omega
  rcases lt_or_ge i p with hilt|hige
  ·exact hwP ((hPeq w).mpr ⟨i,hilt,hwi⟩)
  ·have hip:i=p:=by
    have:i*d≤ p*d:=by omega
    have:=Nat.le_of_mul_le_mul_right this hd_pos
    omega
   have hP1:IsAP (insert w P):=by
    refine⟨a,d,p+1,by omega,fun _=>hd_pos,fun x=>?_⟩
    rw[Zx,hPeq]
    constructor
    ·rintro (rfl|⟨j,hj,rfl⟩)
     ·exact⟨p,by omega,by rw[hwi,hip]⟩
     ·exact⟨j,by omega,rfl⟩
    ·rintro⟨j,hj,rfl⟩
     rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt|rfl
     ·exact Or.inr ⟨j,hjlt,rfl⟩
     ·exact Or.inl (by rw[hwi,hip])
   have hcard1:(insert w P).card=p+1:=by rw[card_insert_of_notMem hwP,hPcard]
   have hle:=hPmax (insert w P) (insert_subset_iff.mpr ⟨hwS,hPS⟩) hP1;omega
 set Clean:=(range p).filter (fun i =>
  ∀ u∈Q,¬ (a+i*d< u/\u< a+(i+1)*d))
 have hClean_card:p-q≤ Clean.card:=by
  set Dirty:=(range p).filter (fun i =>
   ∃ u∈Q,a+i*d< u/\u< a+(i+1)*d)
  have hDirty_le:Dirty.card≤ Q.card:=by
   have hch:∀ i∈Dirty,∃ u∈Q,a+i*d< u/\u< a+(i+1)*d:=by intro i hi;exact (Za.mp hi).2
   let fu:ℕ->ℕ:=fun i=>if hi:i∈Dirty then (hch i hi).choose else 0
   have hfu:∀ i∈Dirty,fu i∈Q/\a+i*d< fu i/\fu i< a+(i+1)*d:=by intro i hi;simpa [fu,dif_pos hi] using (hch i hi).choose_spec
   refine card_le_card_of_injOn fu (fun i hi=>Zc.mpr (hfu i (Zc.mp hi)).1) ?_
   intro i₁ hi₁ i₂ hi₂ heq;have h1:=hfu i₁ (Zc.mp hi₁);have h2:=hfu i₂ (Zc.mp hi₂);rw[heq] at h1
   have hlt1:i₁*d<(i₂+1)*d:=by omega
   have hlt2:i₂*d<(i₁+1)*d:=by omega
   have hle1:i₁< i₂+1:=Nat.lt_of_mul_lt_mul_right hlt1;have hle2:i₂< i₁+1:=Nat.lt_of_mul_lt_mul_right hlt2;omega
  have heqD:(range p).filter (fun i=>¬ ∀ u∈Q,¬ (a+i*d< u/\u< a+(i+1)*d))=Dirty:=by ext i;simp[Dirty]
  have hpart:Clean.card+Dirty.card=p:=by
   have h0:=card_filter_add_card_filter_not (s:=range p)
    (p:=fun i=>∀ u∈Q,¬ (a+i*d< u/\u< a+(i+1)*d))
   rw[heqD,card_range] at h0;exact h0
  omega
 let K:ℕ:=if a+p*d< w then (w-a)/d else (a-w)/d
 let res:ℕ->ℕ:=fun p₀=>if a+p*d< w then K % p₀ else (p₀-K % p₀) % p₀
 have hK_eq:(a+p*d< w->w=a+K*d/\p< K) ∧
        (w< a->a=w+K*d/\2≤ K):=by
  constructor
  ·intro hgt
   have hKdef:K=(w-a)/d:=if_pos hgt
   obtain⟨t,ht⟩:=(Nat.modEq_iff_dvd' (by omega:a≤ w)).mp hmod.symm
   have ht_eq:K=t:=by rw[hKdef,ht,Nat.mul_div_cancel_left _ hd_pos]
   have ht_gt:p< t:=by
    have:p*d< t*d:=by rw[Nat.mul_comm t d];omega
    exact Nat.lt_of_mul_lt_mul_right this
   exact⟨by rw[ht_eq,Nat.mul_comm];omega,by omega⟩
  ·intro hlt
   have hKdef:K=(a-w)/d:=if_neg (by omega)
   obtain⟨t,ht⟩:=(Nat.modEq_iff_dvd' (by omega:w≤ a)).mp hmod
   have ht_eq:K=t:=by rw[hKdef,ht,Nat.mul_div_cancel_left _ hd_pos]
   have ht2:2≤ t:=by
    by_contra hlt2
    have ht01:t=0\/t=1:=by omega
    rcases ht01 with rfl|rfl
    ·omega
    ·have haw:a=w+d:=by simp only[mul_one] at ht;omega
     have hP1:IsAP (insert w P):=by
      refine⟨w,d,p+1,by omega,fun _=>hd_pos,fun x=>?_⟩
      rw[Zx,hPeq]
      constructor
      ·rintro (rfl|⟨j,hj,rfl⟩)
       ·exact⟨0,by omega,by simp⟩
       ·refine⟨j+1,by omega,?_⟩
        rw[haw];ring
      ·rintro⟨j,hj,rfl⟩
       rcases j with _|j
       ·exact Or.inl (by simp)
       ·refine Or.inr ⟨j,by omega,?_⟩
        rw[haw];ring
     have hcard1:(insert w P).card=p+1:=by rw[card_insert_of_notMem hwP,hPcard]
     have hle:=hPmax (insert w P) (insert_subset_iff.mpr ⟨hwS,hPS⟩) hP1;omega
   exact⟨by rw[ht_eq,Nat.mul_comm];omega,by omega⟩
 have hgood_aligned:∀ i∈Clean,∀ j∈Clean,i< j →
   ¬ Qk S {w,a+i*d,a+j*d} →
   ∃ p₀∈(Icc 2 (p-1)).filter Nat.Prime,i % p₀=res p₀/\j % p₀=res p₀:=by
  intro i hi j hj hij hnotbad;have hiP:i< p:=mem_range.mp (Za.mp hi).1;have hjP:j< p:=mem_range.mp (Za.mp hj).1;have hxi:a+i*d∈S:=hPS ((hPeq _).mpr ⟨i,hiP,rfl⟩);have hxj:a+j*d∈S:=hPS ((hPeq _).mpr ⟨j,hjP,rfl⟩)
  have hne_wi:w≠a+i*d:=fun h=>hwP (h ▸ (hPeq _).mpr ⟨i,hiP,rfl⟩)
  have hne_wj:w≠a+j*d:=fun h=>hwP (h ▸ (hPeq _).mpr ⟨j,hjP,rfl⟩)
  have hne_ij:a+i*d≠a+j*d:=by
   have:i*d< j*d:=Nat.mul_lt_mul_of_pos_right hij hd_pos;omega
  have hcard3:({w,a+i*d,a+j*d}:Zf ℕ).card=3:=by
   rw[card_insert_of_notMem,card_insert_of_notMem,card_singleton]
   ·exact Finset.notMem_singleton.mpr hne_ij
   ·simp[hne_wi,hne_wj]
  have hsub3:({w,a+i*d,a+j*d}:Zf ℕ)⊆S:=by
   intro x hx;simp only[Zx,Zj] at hx
   rcases hx with rfl|rfl|rfl <;> assumption
  unfold Qk at hnotbad
  push Not at hnotbad
  obtain⟨A,⟨aA,δ,kA,hkA,hdA,hAeq⟩,hAS,htA⟩:=hnotbad hcard3 hsub3
  have hwA:w∈A:=htA (by simp)
  have hiA:a+i*d∈A:=htA (by simp)
  have hjA:a+j*d∈A:=htA (by simp)
  have hkA2:2≤ kA:=by
   have:3≤ A.card:=by rw[←hcard3];exact Zm htA
   rw[Qo hkA hdA hAeq] at this;omega
  have hδ_pos:0<δ:=hdA (by omega)
  obtain⟨iw,hiw,hweqA⟩:=(hAeq w).mp hwA;obtain⟨ii,hii,hieqA⟩:=(hAeq (a+i*d)).mp hiA;obtain⟨ij,hijA,hjeqA⟩:=(hAeq (a+j*d)).mp hjA
  have hii_lt_ij:ii< ij:=by
   have:a+i*d< a+j*d:=by
    have:=Nat.mul_lt_mul_of_pos_right hij hd_pos;omega
   have:ii*δ< ij*δ:=by omega
   exact Nat.lt_of_mul_lt_mul_right this
  have hdvd_ij:δ ∣ (j-i)*d:=by
   refine⟨ij-ii,?_⟩
   have:(j-i)*d=(a+j*d)-(a+i*d):=by rw[Nat.sub_mul];omega
   rw[this,hieqA,hjeqA]
   have:(aA+ij*δ)-(aA+ii*δ)=(ij-ii)*δ:=by rw[Nat.sub_mul];omega
   rw[this,mul_comm]
  have hδ'_ex:∃ δ':ℕ,2≤δ'/\δ' ∣ (j-i) ∧
    (a+p*d< w->δ' ∣ K-i)/\(w< a->δ' ∣ K+i):=by
   by_cases hdvd_d:d ∣ δ
   ·obtain⟨c,hc⟩:=hdvd_d
    have hc2:2≤ c:=by
     by_contra hlt2
     have hc1:c=1:=by
      rcases Nat.eq_zero_or_pos c with rfl|hcpos
      ·simp at hc;omega
      ·omega
     rw[hc1,mul_one] at hc
     have hAsubR:A⊆Qf S (a+i*d) d :=Qv hAS hd_pos (by rw[←hc];exact hAeq) hiA
     have hwR:w∈Qf S (a+i*d) d:=hAsubR hwA;have hPsubR:P⊆Qf S (a+i*d) d :=Qv hPS hd_pos hPeq ((hPeq _).mpr ⟨i,hiP,rfl⟩)
     have hcard_gt:p+1≤(Qf S (a+i*d) d).card:=by have h1:insert w P⊆Qf S (a+i*d) d:=insert_subset_iff.mpr ⟨hwR,hPsubR⟩;have h2:=Zm h1;rw[card_insert_of_notMem hwP,hPcard] at h2;exact h2
     have hle:=hPmax (Qf S (a+i*d) d) (Qz _ _ _) (Wh hd_pos hxi);omega
    refine⟨c,hc2,?_,?_,?_⟩
    ·rw[hc] at hdvd_ij
     obtain⟨t,ht⟩:=hdvd_ij
     exact⟨t,Nat.eq_of_mul_eq_mul_left hd_pos (by linarith)⟩
    ·intro hgt
     obtain⟨hwK,hKp⟩:=hK_eq.1 hgt
     have hδw:δ ∣ w-(a+i*d):=by
      have hltw:a+i*d< w:=by
       have:i*d< p*d:=Nat.mul_lt_mul_of_pos_right hiP hd_pos;omega
      have hlt_idx:ii< iw:=Nat.lt_of_mul_lt_mul_right (by omega:ii*δ< iw*δ)
      refine⟨iw-ii,?_⟩
      rw[hweqA,hieqA];have:aA+iw*δ-(aA+ii*δ)=(iw-ii)*δ:=by rw[Nat.sub_mul];omega
      rw[this,mul_comm]
     rw[hc,hwK] at hδw;obtain⟨t,ht⟩:=hδw
     have hsubK:a+K*d-(a+i*d)=(K-i)*d:=by rw[Nat.sub_mul];omega
     rw[hsubK] at ht
     exact⟨t,Nat.eq_of_mul_eq_mul_left hd_pos (by linarith)⟩
    ·intro hlt
     obtain⟨haK,-⟩:=hK_eq.2 hlt
     have hδw:δ ∣ (a+i*d)-w:=by
      have hlt_idx:iw< ii:=Nat.lt_of_mul_lt_mul_right (by omega:iw*δ< ii*δ)
      refine⟨ii-iw,?_⟩
      rw[hweqA,hieqA];have:aA+ii*δ-(aA+iw*δ)=(ii-iw)*δ:=by rw[Nat.sub_mul];omega
      rw[this,mul_comm]
     rw[hc,haK] at hδw;obtain⟨t,ht⟩:=hδw
     have haddK:w+K*d+i*d-w=(K+i)*d:=by rw[Nat.add_mul];omega
     rw[haddK] at ht
     exact⟨t,Nat.eq_of_mul_eq_mul_left hd_pos (by linarith)⟩
   ·have hstep_in:a+i*d+δ∈S:=by
     have hmemA:aA+(ii+1)*δ∈A:=(hAeq _).mpr ⟨ii+1,by omega,rfl⟩
     have heq_step:aA+(ii+1)*δ=a+i*d+δ:=by rw[hieqA];ring
     rw[←heq_step];exact hAS hmemA
    have hstep_notP:a+i*d+δ∉P:=by
     intro hmemP;obtain⟨i',-,hi'⟩:=(hPeq _).mp hmemP
     have hge:i≤ i':=Nat.le_of_mul_le_mul_right (by omega:i*d≤ i'*d) hd_pos
     have:δ=(i'-i)*d:=by rw[Nat.sub_mul];omega
     exact hdvd_d ⟨i'-i,by linarith⟩
    have hstep_inQ:a+i*d+δ∈Q:=Ye.mpr ⟨hstep_in,hstep_notP⟩
    have hδ_gt_d:d<δ:=by
     have hclean:=(Za.mp hi).2 (a+i*d+δ) hstep_inQ
     have hne_d:δ≠d:=fun h=>hdvd_d ⟨1,by omega⟩
     have hmul:a+(i+1)*d=a+i*d+d:=by ring
     rw[hmul] at hclean;omega
    set h:=Nat.gcd d δ;have hh_pos:0< h:=Nat.gcd_pos_of_pos_left δ hd_pos;have hh_le_d:h≤ d:=Nat.le_of_dvd hd_pos (Nat.gcd_dvd_left d δ);set δ':=δ/h;have hδ'h:δ'*h=δ:=Nat.div_mul_cancel (Nat.gcd_dvd_right d δ);have hdh:(d/h)*h=d:=Nat.div_mul_cancel (Nat.gcd_dvd_left d δ)
    have hδ'2:2≤δ':=by
     by_contra hlt2;have hlt2':δ'<2:=Nat.lt_of_not_ge hlt2
     rcases Nat.eq_zero_or_pos δ' with h0|hpos
     ·rw[h0] at hδ'h;omega
     ·have h1:δ'=1:=le_antisymm (Nat.lt_succ_iff.mp hlt2') hpos
      rw[h1,one_mul] at hδ'h;omega
    have hcop:Nat.Coprime δ' (d/h):=by rw[Nat.coprime_comm];exact Nat.coprime_div_gcd_div_gcd hh_pos
    refine⟨δ',hδ'2,?_,?_,?_⟩
    ·obtain⟨t,ht⟩:=hdvd_ij
     have hdvd1:δ' ∣ (j-i)*(d/h):=⟨t,Nat.eq_of_mul_eq_mul_right hh_pos (by
      calc ((j-i)*(d/h))*h=(j-i)*((d/h)*h):=by ring
        _=(j-i)*d:=by rw[hdh]
        _=δ*t:=ht
        _=(δ'*h)*t:=by rw[←hδ'h]
        _=(δ'*t)*h:=by ring)⟩
     exact hcop.dvd_of_dvd_mul_right hdvd1
    ·intro hgt
     obtain⟨hwK,hKp⟩:=hK_eq.1 hgt
     have hδw:δ ∣ (K-i)*d:=by
      have hltw:a+i*d< w:=by
       have:i*d< p*d:=Nat.mul_lt_mul_of_pos_right hiP hd_pos;omega
      have hlt_idx:ii< iw:=Nat.lt_of_mul_lt_mul_right (by omega:ii*δ< iw*δ)
      refine⟨iw-ii,?_⟩
      have h1:(K-i)*d=w-(a+i*d):=by rw[hwK,Nat.sub_mul];omega
      rw[h1,hweqA,hieqA]
      have h2:aA+iw*δ-(aA+ii*δ)=(iw-ii)*δ:=by rw[Nat.sub_mul];omega
      rw[h2,mul_comm]
     obtain⟨t,ht⟩:=hδw
     have hdvd1:δ' ∣ (K-i)*(d/h):=⟨t,Nat.eq_of_mul_eq_mul_right hh_pos (by
      calc ((K-i)*(d/h))*h=(K-i)*((d/h)*h):=by ring
        _=(K-i)*d:=by rw[hdh]
        _=δ*t:=ht
        _=(δ'*h)*t:=by rw[←hδ'h]
        _=(δ'*t)*h:=by ring)⟩
     exact hcop.dvd_of_dvd_mul_right hdvd1
    ·intro hlt
     obtain⟨haK,-⟩:=hK_eq.2 hlt
     have hδw:δ ∣ (K+i)*d:=by
      have hlt_idx:iw< ii:=Nat.lt_of_mul_lt_mul_right (by omega:iw*δ< ii*δ)
      refine⟨ii-iw,?_⟩
      have h1:(K+i)*d=(a+i*d)-w:=by rw[haK,Nat.add_mul];omega
      rw[h1,hweqA,hieqA]
      have h2:aA+ii*δ-(aA+iw*δ)=(ii-iw)*δ:=by rw[Nat.sub_mul];omega
      rw[h2,mul_comm]
     obtain⟨t,ht⟩:=hδw
     have hdvd1:δ' ∣ (K+i)*(d/h):=⟨t,Nat.eq_of_mul_eq_mul_right hh_pos (by
      calc ((K+i)*(d/h))*h=(K+i)*((d/h)*h):=by ring
        _=(K+i)*d:=by rw[hdh]
        _=δ*t:=ht
        _=(δ'*h)*t:=by rw[←hδ'h]
        _=(δ'*t)*h:=by ring)⟩
     exact hcop.dvd_of_dvd_mul_right hdvd1
  obtain⟨δ',hδ'2,hδ'ij,hδ'gt,hδ'lt⟩:=hδ'_ex;set p₀:=δ'.minFac
  have hp₀_pr:p₀.Prime:=Nat.minFac_prime (by omega)
  have hp₀_dvd:p₀ ∣ δ':=Nat.minFac_dvd δ';have hp₀_ij:p₀ ∣ j-i:=hp₀_dvd.trans hδ'ij
  have hp₀_le:p₀≤ p-1:=(Nat.le_of_dvd (by omega:0< j-i) hp₀_ij).trans (by omega)
  have hmod_ij:i % p₀=j % p₀:=(Nat.modEq_iff_dvd' (le_of_lt hij)).mpr hp₀_ij
  have hi_res:i % p₀=res p₀:=by
   rcases hw_not_in_range with hlt|hgt
   ·rw[show res p₀=(p₀-K % p₀) % p₀ from if_neg (by omega)]
    exact Vv hp₀_pr.pos (hp₀_dvd.trans (hδ'lt hlt))
   ·rw[show res p₀=K % p₀ from if_pos hgt]
    obtain⟨-,hKp⟩:=hK_eq.1 hgt
    exact (Nat.modEq_iff_dvd' (by omega:i≤ K)).mpr (hp₀_dvd.trans (hδ'gt hgt))
  exact⟨p₀,Za.mpr ⟨Zb.mpr ⟨hp₀_pr.two_le,hp₀_le⟩,hp₀_pr⟩,hi_res,by rw[←hmod_ij];exact hi_res⟩
 set GoodPairs:=(range p ×ˢ range p).filter (fun z =>
  z.1< z.2/\∃ p₀∈(Icc 2 (p-1)).filter Nat.Prime,z.1 % p₀=res p₀/\z.2 % p₀=res p₀)
 set AllClean:=(Clean ×ˢ Clean).filter (fun z=>z.1< z.2)
 set BadPairs:=AllClean \ GoodPairs;have hAllClean:2*AllClean.card=Clean.card*(Clean.card-1):=Xf Clean
 have hinj_bp:Set.InjOn (fun z:ℕ × ℕ=>({w,a+z.1*d,a+z.2*d}:Zf ℕ))
   (BadPairs:Set (ℕ × ℕ)):=by
  intro ⟨i₁,j₁⟩ h1 ⟨i₂,j₂⟩ h2 heq;have h1':=Za.mp (Ye.mp (Zc.mp h1)).1;have h2':=Za.mp (Ye.mp (Zc.mp h2)).1;dsimp only at h1' h2';have hi1:i₁< p:=mem_range.mp (Za.mp (Zh.mp h1'.1).1).1;have hj1:j₁< p:=mem_range.mp (Za.mp (Zh.mp h1'.1).2).1;have hi2:i₂< p:=mem_range.mp (Za.mp (Zh.mp h2'.1).1).1;have hj2:j₂< p:=mem_range.mp (Za.mp (Zh.mp h2'.1).2).1
  have hlt1:a+i₁*d< a+j₁*d:=by
   have:=Nat.mul_lt_mul_of_pos_right h1'.2 hd_pos;omega
  have hlt2:a+i₂*d< a+j₂*d:=by
   have:=Nat.mul_lt_mul_of_pos_right h2'.2 hd_pos;omega
  have herase:({a+i₁*d,a+j₁*d}:Zf ℕ)={a+i₂*d,a+j₂*d}:=by
   have hnw1:w∉({a+i₁*d,a+j₁*d}:Zf ℕ):=by
    simp only[Zx,Zj,not_or]
    exact⟨fun h=>hwP (h ▸ (hPeq _).mpr ⟨i₁,hi1,rfl⟩),fun h=>hwP (h ▸ (hPeq _).mpr ⟨j₁,hj1,rfl⟩)⟩
   have hnw2:w∉({a+i₂*d,a+j₂*d}:Zf ℕ):=by
    simp only[Zx,Zj,not_or]
    exact⟨fun h=>hwP (h ▸ (hPeq _).mpr ⟨i₂,hi2,rfl⟩),fun h=>hwP (h ▸ (hPeq _).mpr ⟨j₂,hj2,rfl⟩)⟩
   have:=congrArg (fun s=>erase s w) heq
   simpa [erase_insert hnw1,erase_insert hnw2] using this
  have hmin:a+i₁*d=a+i₂*d:=by
   have h1m:a+i₁*d∈({a+i₂*d,a+j₂*d}:Zf ℕ):=by rw[←herase];simp
   have h2m:a+i₂*d∈({a+i₁*d,a+j₁*d}:Zf ℕ):=by rw[herase];simp
   simp only[Zx,Zj] at h1m h2m;omega
  have hmax:a+j₁*d=a+j₂*d:=by
   have h1m:a+j₁*d∈({a+i₂*d,a+j₂*d}:Zf ℕ):=by rw[←herase];simp
   have h2m:a+j₂*d∈({a+i₁*d,a+j₁*d}:Zf ℕ):=by rw[herase];simp
   simp only[Zx,Zj] at h1m h2m;omega
  ext <;> dsimp
  ·exact Nat.eq_of_mul_eq_mul_right hd_pos (by omega)
  ·exact Nat.eq_of_mul_eq_mul_right hd_pos (by omega)
 have hmaps_bp:Set.MapsTo (fun z:ℕ × ℕ=>({w,a+z.1*d,a+z.2*d}:Zf ℕ))
   (BadPairs:Set (ℕ × ℕ)) (((Qb S).filter (fun t=>w∈t/\t.erase w⊆P)):Set (Zf ℕ)):=by
  intro ⟨i,j⟩ hij;obtain⟨hAC,hnotG⟩:=Ye.mp (Zc.mp hij);obtain⟨hCC,hlt⟩:=Za.mp hAC;obtain⟨hiC,hjC⟩:=Zh.mp hCC;have hiP:=mem_range.mp (Za.mp hiC).1;have hjP:=mem_range.mp (Za.mp hjC).1
  have hbad:Qk S {w,a+i*d,a+j*d}:=by
   by_contra hnb;obtain⟨p₀,hp₀,m1,m2⟩:=hgood_aligned i hiC j hjC hlt hnb
   exact hnotG (Za.mpr ⟨Zh.mpr
    ⟨mem_range.mpr hiP,mem_range.mpr hjP⟩,hlt,p₀,hp₀,m1,m2⟩)
  refine Zc.mpr (Za.mpr ⟨(Qh S _).mpr hbad,by simp,?_⟩)
  intro x hx;obtain⟨hxw,hxin⟩:=Zw.mp hx;simp only[Zx,Zj] at hxin
  rcases hxin with rfl|rfl|rfl
  ·exact absurd rfl hxw
  ·exact (hPeq _).mpr ⟨i,hiP,rfl⟩
  ·exact (hPeq _).mpr ⟨j,hjP,rfl⟩
 have hbp_le:BadPairs.card≤((Qb S).filter (fun t=>w∈t/\t.erase w⊆P)).card :=card_le_card_of_injOn _ hmaps_bp hinj_bp
 have hGood_le:(GoodPairs.card:ℝ)≤(3/8:ℝ)*(p:ℝ)^2+(p:ℝ)*(log (p:ℝ)+2) :=Wy p (by omega) ((Icc 2 (p-1)).filter Nat.Prime) (Zl _ _) res
 have hlog_le:log (p:ℝ)≤(p:ℝ)/25-2:=by
  have hpR:(5049:ℝ)≤(p:ℝ):=by exact_mod_cast hp_big
  have hsq_pos:0< Real.sqrt (p:ℝ):=Real.sqrt_pos.mpr (by linarith)
  have hlog_sq:log (p:ℝ)=2*log (Real.sqrt (p:ℝ)):=by
   rw[Real.log_sqrt (by linarith)];ring
  have hle1:log (Real.sqrt (p:ℝ))≤ Real.sqrt (p:ℝ)-1 :=Real.log_le_sub_one_of_pos hsq_pos
  have hsq_le:Real.sqrt (p:ℝ)≤(p:ℝ)/50:=by
   rw[Real.sqrt_le_left (by linarith)];nlinarith
  linarith
 have hBad_ge:(AllClean.card:ℝ)-(GoodPairs.card:ℝ)≤(BadPairs.card:ℝ):=by
  have h1:AllClean.card≤ BadPairs.card+GoodPairs.card:=by have hs:BadPairs.card+(AllClean∩GoodPairs).card=AllClean.card :=card_sdiff_add_card_inter AllClean GoodPairs;have hi:(AllClean∩GoodPairs).card≤ GoodPairs.card :=Zm Yg;omega
  have h1R:(AllClean.card:ℝ)≤(BadPairs.card:ℝ)+(GoodPairs.card:ℝ):=by exact_mod_cast h1
  linarith
 have hAC_ge:((p-q:ℕ):ℝ)*(((p-q:ℕ):ℝ)-1)/2≤(AllClean.card:ℝ):=by
  have h1:(p-q)*(p-q-1)≤2*AllClean.card:=by rw[hAllClean];exact Nat.mul_le_mul hClean_card (Nat.sub_le_sub_right hClean_card 1)
  have h1R:((p-q:ℕ):ℝ)*((p-q-1:ℕ):ℝ)≤2*(AllClean.card:ℝ):=by exact_mod_cast h1
  have hsub1:((p-q-1:ℕ):ℝ)=((p-q:ℕ):ℝ)-1:=by
   rw[Nat.cast_sub (by omega)];simp
  rw[hsub1] at h1R;linarith
 have hp_le_m:p≤ m:=hPcard ▸ Zm hPS
 have hpq_R:((p-q:ℕ):ℝ)=(p:ℝ)-(q:ℝ):=Nat.cast_sub (by omega)
 have hm_eq:(m:ℝ)=(p:ℝ)+(q:ℝ):=by exact_mod_cast (by omega:m=p+q)
 have hq_lt:100*(q:ℝ)<(m:ℝ):=by exact_mod_cast hq2
 have hp_R:(5049:ℝ)≤(p:ℝ):=by exact_mod_cast hp_big
 have hbp_R:(BadPairs.card:ℝ)≤(((Qb S).filter (fun t=>w∈t/\t.erase w⊆P)).card:ℝ):=by exact_mod_cast hbp_le
 have hfinalR:(m:ℝ)^2≤100*(((Qb S).filter (fun t=>w∈t/\t.erase w⊆P)).card:ℝ):=by nlinarith only[hGood_le,hlog_le,hBad_ge,hAC_ge,hpq_R,hm_eq,hq_lt,hp_R,hbp_R,Nat.cast_nonneg (α:=ℝ) q]
 exact_mod_cast hfinalR

end Szabo272
