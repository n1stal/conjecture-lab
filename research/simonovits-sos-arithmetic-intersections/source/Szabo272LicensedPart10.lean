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
public import Szabo272LicensedPart09

@[expose] public section
namespace Szabo272
open Finset Filter Asymptotics
open Real (log)
lemma W7 {S P:Zf ℕ} {a d p q w b r:ℕ} {dir:Bool}
  (hPS:P⊆S) (hPcard:P.card=p)
  (hPeq:∀ x,x∈P↔∃ i< p,x=a+i*d)
  (hm:5100≤ S.card) (hq_def:q=S.card-p) (hq2:100*q< S.card)
  (hd_pos:0< d) (hwS:w∈S) (hmod:w % d≠a % d)
  (hr_big:2500≤ r) (_hrp:r≤ p) (hp_le_2r:p≤2*r+1)
  (hmemP:∀ i< r,(if dir then b+i*d else b-i*d)∈P)
  (hwb:if dir then w< b else b< w/\(r-1)*d≤ b)
  (hmodP:∀ i< r,(if dir then b+i*d else b-i*d) % d=a % d) :
  S.card^2≤100*((Qb S).filter (fun t=>w∈t/\t.erase w⊆P)).card:=by
 set m:=S.card;set Q:=S \ P
 have hQcard:Q.card=q:=by have h1:Q.card+P.card=m:=Yb hPS;omega
 let pt:ℕ->ℕ:=fun i=>if dir then b+i*d else b-i*d
 have hdist:∀ i< r,(if dir then pt i-w else w-pt i) =(if dir then b-w else w-b)+i*d:=by
  intro i hi
  cases dir
  ·simp only[pt,Bool.false_eq_true,↓reduceIte] at hwb ⊢
   have:i*d≤ b:=(Yc d (by omega:i≤ r-1)).trans hwb.2
   omega
  ·simp only[pt,↓reduceIte] at hwb ⊢;omega
 set gap0:=if dir then b-w else w-b
 have hgap0_pos:0< gap0:=by cases dir <;> simp[gap0] at hwb ⊢ <;> omega
 have hd_not_dvd:¬ (d ∣ gap0):=by
  intro ⟨t,ht⟩
  have hb0:b % d=a % d:=by simpa [pt] using hmodP 0 (by omega)
  apply hmod;rw[←hb0]
  cases dir
  ·simp only[gap0,Bool.false_eq_true,↓reduceIte] at ht hwb
   exact ((Nat.modEq_iff_dvd' hwb.1.le).mpr ⟨t,ht⟩).symm
  ·simp only[gap0,↓reduceIte] at ht hwb
   exact (Nat.modEq_iff_dvd' hwb.le).mpr ⟨t,ht⟩
 set g:=Nat.gcd d gap0;have hg_pos:0< g:=Nat.gcd_pos_of_pos_left gap0 hd_pos;set d':=d/g;set c₀:=gap0/g;have hd'g:d'*g=d:=Nat.div_mul_cancel (Nat.gcd_dvd_left d gap0);have hc₀g:c₀*g=gap0:=Nat.div_mul_cancel (Nat.gcd_dvd_right d gap0)
 have hcop_cd:Nat.Coprime c₀ d':=by rw[Nat.coprime_comm];exact Nat.coprime_div_gcd_div_gcd hg_pos
 set Clean:=(range r).filter (fun i =>
  ∀ u∈Q,¬ (min (pt i) (pt (i+1))< u/\u< max (pt i) (pt (i+1))))
 have hClean_card:r-q≤ Clean.card:=by
  set Dirty:=(range r).filter (fun i =>
   ∃ u∈Q,min (pt i) (pt (i+1))< u/\u< max (pt i) (pt (i+1)))
  have hDirty_le:Dirty.card≤ Q.card:=by
   have hch:∀ i∈Dirty,∃ u∈Q,min (pt i) (pt (i+1))< u/\u< max (pt i) (pt (i+1)):=by intro i hi;exact (Za.mp hi).2
   let fu:ℕ->ℕ:=fun i=>if hi:i∈Dirty then (hch i hi).choose else 0
   have hfu:∀ i∈Dirty,fu i∈Q/\min (pt i) (pt (i+1))< fu i/\fu i< max (pt i) (pt (i+1)):=by intro i hi;simpa [fu,dif_pos hi] using (hch i hi).choose_spec
   refine card_le_card_of_injOn fu
    (fun i hi=>Zc.mpr (hfu i (Zc.mp hi)).1) ?_
   intro i₁ hi₁ i₂ hi₂ heq;have h1:=hfu i₁ (Zc.mp hi₁);have h2:=hfu i₂ (Zc.mp hi₂);rw[heq] at h1
   cases dir
   ·simp only[pt,Bool.false_eq_true,↓reduceIte] at h1 h2 hwb
    rcases lt_trichotomy i₁ i₂ with hlt|heqi|hgt
    ·exfalso
     have hle1:b-i₂*d≤ b-(i₁+1)*d :=Nat.sub_le_sub_left (Yc d (by omega)) b
     have hmin1:min (b-i₁*d) (b-(i₁+1)*d)=b-(i₁+1)*d :=Yj (Nat.sub_le_sub_left (Yc d (by omega)) b)
     have hmax2:max (b-i₂*d) (b-(i₂+1)*d)=b-i₂*d :=Yk (Nat.sub_le_sub_left (Yc d (by omega)) b)
     rw[hmin1] at h1;rw[hmax2] at h2;omega
    ·exact heqi
    ·exfalso
     have hle1:b-i₁*d≤ b-(i₂+1)*d :=Nat.sub_le_sub_left (Yc d (by omega)) b
     have hmin2:min (b-i₂*d) (b-(i₂+1)*d)=b-(i₂+1)*d :=Yj (Nat.sub_le_sub_left (Yc d (by omega)) b)
     have hmax1:max (b-i₁*d) (b-(i₁+1)*d)=b-i₁*d :=Yk (Nat.sub_le_sub_left (Yc d (by omega)) b)
     rw[hmax1] at h1;rw[hmin2] at h2;omega
   ·simp only[pt,↓reduceIte] at h1 h2
    have hm1:min (b+i₁*d) (b+(i₁+1)*d)=b+i₁*d :=Yl (Nat.add_le_add_left (Yc d (by omega)) b)
    have hM1:max (b+i₁*d) (b+(i₁+1)*d)=b+(i₁+1)*d :=Yi (Nat.add_le_add_left (Yc d (by omega)) b)
    have hm2:min (b+i₂*d) (b+(i₂+1)*d)=b+i₂*d :=Yl (Nat.add_le_add_left (Yc d (by omega)) b)
    have hM2:max (b+i₂*d) (b+(i₂+1)*d)=b+(i₂+1)*d :=Yi (Nat.add_le_add_left (Yc d (by omega)) b)
    rw[hm1,hM1] at h1;rw[hm2,hM2] at h2
    have hlt1:i₁*d<(i₂+1)*d:=by omega
    have hlt2:i₂*d<(i₁+1)*d:=by omega
    have:=Nat.lt_of_mul_lt_mul_right hlt1
    have:=Nat.lt_of_mul_lt_mul_right hlt2
    omega
  have heqD:(range r).filter
    (fun i=>¬ ∀ u∈Q,¬ (min (pt i) (pt (i+1))< u/\u< max (pt i) (pt (i+1))))=Dirty:=by
   ext i;simp only[Dirty,Za,not_forall,not_not,exists_prop]
  have hpart:Clean.card+Dirty.card=r:=by
   have h0:=card_filter_add_card_filter_not (s:=range r)
    (p:=fun i=>∀ u∈Q,¬ (min (pt i) (pt (i+1))< u/\u< max (pt i) (pt (i+1))))
   rw[heqD,card_range] at h0;exact h0
  omega
 set Pset:=(Icc 2 (r-1)).filter (fun p₀=>p₀.Prime/\¬ (p₀ ∣ d'))
 have hres_ex:∀ p₀:ℕ,∃ r₀:ℕ,∀ i:ℕ,p₀∈Pset->p₀ ∣ c₀+i*d'->i % p₀=r₀:=by
  intro p₀
  by_cases hex:∃ i,p₀∈Pset/\p₀ ∣ c₀+i*d'
  ·obtain⟨i₀,hp₀,hdvd₀⟩:=hex
   refine⟨i₀ % p₀,fun i hp₀' hdvd=>?_⟩
   have hp₀_pr:p₀.Prime:=(Za.mp hp₀).2.1;have hndvd:¬ (p₀ ∣ d'):=(Za.mp hp₀).2.2
   rcases le_total i i₀ with hle|hge
   ·have hdiff:p₀ ∣ (i₀-i)*d':=by
     have:(c₀+i₀*d')-(c₀+i*d')=(i₀-i)*d':=by rw[Nat.sub_mul];omega
     rw[←this];exact Nat.dvd_sub hdvd₀ hdvd
    have hdi:p₀ ∣ i₀-i:=(hp₀_pr.dvd_mul.mp hdiff).resolve_right hndvd;exact (Nat.modEq_iff_dvd' hle).mpr hdi
   ·have hdiff:p₀ ∣ (i-i₀)*d':=by
     have:(c₀+i*d')-(c₀+i₀*d')=(i-i₀)*d':=by rw[Nat.sub_mul];omega
     rw[←this];exact Nat.dvd_sub hdvd hdvd₀
    have hdi:p₀ ∣ i-i₀:=(hp₀_pr.dvd_mul.mp hdiff).resolve_right hndvd;exact ((Nat.modEq_iff_dvd' hge).mpr hdi).symm
  ·exact⟨0,fun i hp₀ hdvd=>absurd ⟨i,hp₀,hdvd⟩ hex⟩
 choose res hres using hres_ex
 have hgood_aligned:∀ i∈Clean,∀ j∈Clean,i< j →
   ¬ Qk S {w,pt i,pt j} →
   ∃ p₀∈Pset,i % p₀=res p₀/\j % p₀=res p₀:=by
  intro i hi j hj hij hnotbad;have hiR:=mem_range.mp (Za.mp hi).1;have hjR:=mem_range.mp (Za.mp hj).1;have hxiS:pt i∈S:=hPS (hmemP i hiR);have hxjS:pt j∈S:=hPS (hmemP j hjR)
  have hne_wi:w≠pt i:=fun h=>hmod (by rw[h];exact hmodP i hiR)
  have hne_wj:w≠pt j:=fun h=>hmod (by rw[h];exact hmodP j hjR)
  have hgap_pt:(if dir then pt j-pt i else pt i-pt j)=(j-i)*d:=by
   cases dir
   ·simp only[pt,Bool.false_eq_true,↓reduceIte] at hwb ⊢
    have:j*d≤ b:=(Yc d (by omega:j≤ r-1)).trans hwb.2
    have:i*d≤ j*d:=Yc d (le_of_lt hij)
    rw[Nat.sub_mul];omega
   ·simp only[pt,↓reduceIte];rw[Nat.sub_mul];omega
  have hne_ij:pt i≠pt j:=by
   have hpos:0<(j-i)*d:=Nat.mul_pos (by omega) hd_pos
   cases dir <;> simp only[Bool.false_eq_true,↓reduceIte] at hgap_pt <;> omega
  have hcard3:({w,pt i,pt j}:Zf ℕ).card=3:=by
   rw[card_insert_of_notMem,card_insert_of_notMem,card_singleton]
   ·exact Finset.notMem_singleton.mpr hne_ij
   ·simp[hne_wi,hne_wj]
  have hsub3:({w,pt i,pt j}:Zf ℕ)⊆S:=by
   intro x hx;simp only[Zx,Zj] at hx
   rcases hx with rfl|rfl|rfl <;> assumption
  unfold Qk at hnotbad
  push Not at hnotbad
  obtain⟨A,⟨aA,δ,kA,hkA,hdA,hAeq⟩,hAS,htA⟩:=hnotbad hcard3 hsub3
  have hwA:w∈A:=htA (by simp)
  have hiA:pt i∈A:=htA (by simp)
  have hjA:pt j∈A:=htA (by simp)
  have hkA2:2≤ kA:=by
   have:3≤ A.card:=by rw[←hcard3];exact Zm htA
   rw[Qo hkA hdA hAeq] at this;omega
  have hδ_pos:0<δ:=hdA (by omega)
  obtain⟨iw,hiw,hweqA⟩:=(hAeq w).mp hwA;obtain⟨ii,hii,hieqA⟩:=(hAeq (pt i)).mp hiA;obtain⟨ij,hijA,hjeqA⟩:=(hAeq (pt j)).mp hjA
  have hdvd_ij:δ ∣ (j-i)*d:=by
   cases dir
   ·simp only[Bool.false_eq_true,↓reduceIte] at hgap_pt
    have hlt_pt:pt j< pt i:=by
     have:=Nat.mul_pos (by omega:0< j-i) hd_pos;omega
    have hlt_idx:ij< ii:=Nat.lt_of_mul_lt_mul_right (by omega:ij*δ< ii*δ)
    refine⟨ii-ij,?_⟩
    rw[←hgap_pt,hieqA,hjeqA]
    have:aA+ii*δ-(aA+ij*δ)=(ii-ij)*δ:=by rw[Nat.sub_mul];omega
    rw[this,mul_comm]
   ·simp only[↓reduceIte] at hgap_pt
    have hlt_pt:pt i< pt j:=by
     have:=Nat.mul_pos (by omega:0< j-i) hd_pos;omega
    have hlt_idx:ii< ij:=Nat.lt_of_mul_lt_mul_right (by omega:ii*δ< ij*δ)
    refine⟨ij-ii,?_⟩
    rw[←hgap_pt,hieqA,hjeqA]
    have:aA+ij*δ-(aA+ii*δ)=(ij-ii)*δ:=by rw[Nat.sub_mul];omega
    rw[this,mul_comm]
  have hdvd_wi:δ ∣ gap0+i*d:=by
   have hdi:=hdist i hiR
   cases dir
   ·simp only[Bool.false_eq_true,↓reduceIte] at hdi
    have hlt_pt:pt i< w:=by omega
    have hlt_idx:ii< iw:=Nat.lt_of_mul_lt_mul_right (by omega:ii*δ< iw*δ)
    refine⟨iw-ii,?_⟩
    rw[←hdi,hweqA,hieqA]
    have:aA+iw*δ-(aA+ii*δ)=(iw-ii)*δ:=by rw[Nat.sub_mul];omega
    rw[this,mul_comm]
   ·simp only[↓reduceIte] at hdi
    have hlt_pt:w< pt i:=by omega
    have hlt_idx:iw< ii:=Nat.lt_of_mul_lt_mul_right (by omega:iw*δ< ii*δ)
    refine⟨ii-iw,?_⟩
    rw[←hdi,hweqA,hieqA]
    have:aA+ii*δ-(aA+iw*δ)=(ii-iw)*δ:=by rw[Nat.sub_mul];omega
    rw[this,mul_comm]
  have hndvd_d:¬ (d ∣ δ):=fun hdvd =>
   hd_not_dvd ((Nat.dvd_add_left (dvd_mul_left d i)).mp (hdvd.trans hdvd_wi))
  have hδ_gt_d:d<δ:=by
   have hclean:=(Za.mp hi).2
   have hne_d:δ≠d:=fun h=>hndvd_d ⟨1,by omega⟩
   cases dir
   ·have hlt_pt:pt j< pt i:=by
     simp only[Bool.false_eq_true,↓reduceIte] at hgap_pt
     have:=Nat.mul_pos (by omega:0< j-i) hd_pos;omega
    have hlt_idx:ij< ii:=Nat.lt_of_mul_lt_mul_right (by omega:ij*δ< ii*δ)
    have hmemA:aA+(ii-1)*δ∈A:=(hAeq _).mpr ⟨ii-1,by omega,rfl⟩
    have huS:aA+(ii-1)*δ∈S:=hAS hmemA
    have hu_eq:aA+(ii-1)*δ+δ=pt i:=by
     rw[hieqA];have:(ii-1)*δ+δ=ii*δ:=by
      obtain⟨t,ht⟩:∃ t,ii=t+1:=⟨ii-1,by omega⟩
      rw[ht];simp;ring
     omega
    have hu_notP:aA+(ii-1)*δ∉P:=by
     intro hP'
     have hmodu:(aA+(ii-1)*δ) % d=a % d:=by obtain⟨s,-,hs⟩:=(hPeq _).mp hP';rw[hs,Nat.add_mul_mod_self_right]
     have hmodi:pt i % d=a % d:=hmodP i hiR
     have hdvd:d ∣ δ:=by
      have hd1:=(Nat.modEq_iff_dvd' (by omega:aA+(ii-1)*δ≤ pt i)).mp (hmodu.trans hmodi.symm)
      have hsub:pt i-(aA+(ii-1)*δ)=δ:=by omega
      rwa[hsub] at hd1
     exact hndvd_d hdvd
    have huQ:aA+(ii-1)*δ∈Q:=Ye.mpr ⟨huS,hu_notP⟩;have hc:=hclean (aA+(ii-1)*δ) huQ;simp only[pt,Bool.false_eq_true,↓reduceIte] at hc hu_eq hwb
    have hle_b:(i+1)*d≤ b:=by
     have:i+1≤ r-1:=by omega
     exact (Yc d this).trans hwb.2
    have hmin:min (b-i*d) (b-(i+1)*d)=b-(i+1)*d :=Yj (Nat.sub_le_sub_left (Yc d (by omega)) b)
    have hmax:max (b-i*d) (b-(i+1)*d)=b-i*d :=Yk (Nat.sub_le_sub_left (Yc d (by omega)) b)
    rw[hmin,hmax] at hc
    have hstep_sub:b-i*d-(b-(i+1)*d)=d:=by
     have:(i+1)*d=i*d+d:=by ring
     omega
    omega
   ·have hlt_pt:pt i< pt j:=by
     simp only[↓reduceIte] at hgap_pt
     have:=Nat.mul_pos (by omega:0< j-i) hd_pos;omega
    have hlt_idx:ii< ij:=Nat.lt_of_mul_lt_mul_right (by omega:ii*δ< ij*δ)
    have hmemA:aA+(ii+1)*δ∈A:=(hAeq _).mpr ⟨ii+1,by omega,rfl⟩
    have huS:aA+(ii+1)*δ∈S:=hAS hmemA
    have hu_eq:aA+(ii+1)*δ=pt i+δ:=by rw[hieqA];ring
    have hu_notP:pt i+δ∉P:=by
     intro hP'
     have hmodu:(pt i+δ) % d=a % d:=by obtain⟨s,-,hs⟩:=(hPeq _).mp hP';rw[hs,Nat.add_mul_mod_self_right]
     have hmodi:pt i % d=a % d:=hmodP i hiR
     have hdvd:d ∣ δ:=by
      have:=(Nat.modEq_iff_dvd' (Nat.le_add_right (pt i) δ)).mp (hmodi.trans hmodu.symm)
      simpa using this
     exact hndvd_d hdvd
    have huQ:pt i+δ∈Q:=Ye.mpr ⟨hu_eq ▸ huS,hu_notP⟩;have hc:=hclean (pt i+δ) huQ;simp only[pt,↓reduceIte] at hc
    have hmin:min (b+i*d) (b+(i+1)*d)=b+i*d :=Yl (Nat.add_le_add_left (Yc d (by omega)) b)
    have hmax:max (b+i*d) (b+(i+1)*d)=b+(i+1)*d :=Yi (Nat.add_le_add_left (Yc d (by omega)) b)
    rw[hmin,hmax] at hc
    have hmul:b+(i+1)*d=b+i*d+d:=by ring
    rw[hmul] at hc;omega
  set h:=Nat.gcd d δ;have hh_pos:0< h:=Nat.gcd_pos_of_pos_left δ hd_pos;have hh_le_d:h≤ d:=Nat.le_of_dvd hd_pos (Nat.gcd_dvd_left d δ);set δ':=δ/h;have hδ'h:δ'*h=δ:=Nat.div_mul_cancel (Nat.gcd_dvd_right d δ);have hdh:(d/h)*h=d:=Nat.div_mul_cancel (Nat.gcd_dvd_left d δ)
  have hδ'2:2≤δ':=by
   by_contra hlt2;have hlt2':δ'<2:=Nat.lt_of_not_ge hlt2
   rcases Nat.eq_zero_or_pos δ' with h0|hpos
   ·rw[h0] at hδ'h;omega
   ·have h1:δ'=1:=le_antisymm (Nat.lt_succ_iff.mp hlt2') hpos
    rw[h1,one_mul] at hδ'h;omega
  have hcop_h:Nat.Coprime δ' (d/h):=by rw[Nat.coprime_comm];exact Nat.coprime_div_gcd_div_gcd hh_pos
  have hδ'ij:δ' ∣ j-i:=by
   obtain⟨t,ht⟩:=hdvd_ij
   have hdvd1:δ' ∣ (j-i)*(d/h):=⟨t,Nat.eq_of_mul_eq_mul_right hh_pos (by
    calc ((j-i)*(d/h))*h=(j-i)*((d/h)*h):=by ring
      _=(j-i)*d:=by rw[hdh]
      _=δ*t:=ht
      _=(δ'*h)*t:=by rw[←hδ'h]
      _=(δ'*t)*h:=by ring)⟩
   exact hcop_h.dvd_of_dvd_mul_right hdvd1
  have hh_dvd_g:h ∣ g:=by
   refine Nat.dvd_gcd (Nat.gcd_dvd_left d δ) ?_
   have h1:h ∣ gap0+i*d:=(Nat.gcd_dvd_right d δ).trans hdvd_wi;have h2:h ∣ i*d:=dvd_mul_of_dvd_right (Nat.gcd_dvd_left d δ) i;exact (Nat.dvd_add_left h2).mp h1
  have hgh:(g/h)*h=g:=Nat.div_mul_cancel hh_dvd_g
  have hcop_gh:Nat.Coprime δ' (g/h):=by
   have hgh_dvd:g/h ∣ d/h:=by
    obtain⟨t,ht⟩:=Nat.gcd_dvd_left d gap0
    refine⟨t,Nat.eq_of_mul_eq_mul_right hh_pos ?_⟩
    have hstep1:g*t=((g/h)*h)*t:=congrArg (·*t) hgh.symm
    calc (d/h)*h=d:=hdh
      _=g*t:=ht
      _=((g/h)*h)*t:=hstep1
      _=((g/h)*t)*h:=by ring
   exact hcop_h.coprime_dvd_right hgh_dvd
  have hδ'ci:δ' ∣ c₀+i*d':=by
   obtain⟨t,ht⟩:=hdvd_wi
   have hdvd1:δ' ∣ (c₀+i*d')*(g/h):=⟨t,Nat.eq_of_mul_eq_mul_right hh_pos (by
    calc ((c₀+i*d')*(g/h))*h=(c₀+i*d')*((g/h)*h):=by ring
      _=(c₀+i*d')*g:=by rw[hgh]
      _=c₀*g+i*(d'*g):=by ring
      _=gap0+i*d:=by rw[hc₀g,hd'g]
      _=δ*t:=ht
      _=(δ'*h)*t:=by rw[←hδ'h]
      _=(δ'*t)*h:=by ring)⟩
   exact hcop_gh.dvd_of_dvd_mul_right hdvd1
  set p₀:=δ'.minFac
  have hp₀_pr:p₀.Prime:=Nat.minFac_prime (by omega)
  have hp₀_dvd:p₀ ∣ δ':=Nat.minFac_dvd δ';have hp₀_ij:p₀ ∣ j-i:=hp₀_dvd.trans hδ'ij;have hp₀_ci:p₀ ∣ c₀+i*d':=hp₀_dvd.trans hδ'ci
  have hp₀_ndvd:¬ (p₀ ∣ d'):=by intro hdvd_d';have hc₀_dvd:p₀ ∣ c₀:=(Nat.dvd_add_left (dvd_mul_of_dvd_right hdvd_d' i)).mp hp₀_ci;have h1:p₀ ∣ Nat.gcd c₀ d':=Nat.dvd_gcd hc₀_dvd hdvd_d';rw[hcop_cd.gcd_eq_one] at h1;exact hp₀_pr.not_dvd_one h1
  have hp₀_le:p₀≤ r-1:=(Nat.le_of_dvd (by omega:0< j-i) hp₀_ij).trans (by omega)
  have hp₀_in:p₀∈Pset:=Za.mpr
   ⟨Zb.mpr ⟨hp₀_pr.two_le,hp₀_le⟩,hp₀_pr,hp₀_ndvd⟩
  have hi_mod:i % p₀=res p₀:=hres p₀ i hp₀_in hp₀_ci
  have hj_mod:j % p₀=res p₀:=by rw[←hi_mod];exact ((Nat.modEq_iff_dvd' (le_of_lt hij)).mpr hp₀_ij).symm
  exact⟨p₀,hp₀_in,hi_mod,hj_mod⟩
 set GoodPairs:=(range r ×ˢ range r).filter (fun z =>
  z.1< z.2/\∃ p₀∈Pset,z.1 % p₀=res p₀/\z.2 % p₀=res p₀)
 set AllClean:=(Clean ×ˢ Clean).filter (fun z=>z.1< z.2)
 set BadPairs:=AllClean \ GoodPairs;have hAllClean:2*AllClean.card=Clean.card*(Clean.card-1):=Xf Clean
 have hinj_bp:Set.InjOn (fun z:ℕ × ℕ=>({w,pt z.1,pt z.2}:Zf ℕ))
   (BadPairs:Set (ℕ × ℕ)):=by
  intro ⟨i₁,j₁⟩ h1 ⟨i₂,j₂⟩ h2 heq;have h1':=Za.mp (Ye.mp (Zc.mp h1)).1;have h2':=Za.mp (Ye.mp (Zc.mp h2)).1;dsimp only at h1' h2';have hi1:i₁< r:=mem_range.mp (Za.mp (Zh.mp h1'.1).1).1;have hj1:j₁< r:=mem_range.mp (Za.mp (Zh.mp h1'.1).2).1;have hi2:i₂< r:=mem_range.mp (Za.mp (Zh.mp h2'.1).1).1;have hj2:j₂< r:=mem_range.mp (Za.mp (Zh.mp h2'.1).2).1
  have hnw1:w∉({pt i₁,pt j₁}:Zf ℕ):=by
   simp only[Zx,Zj,not_or]
   exact⟨fun h=>hmod (by rw[h];exact hmodP i₁ hi1),fun h=>hmod (by rw[h];exact hmodP j₁ hj1)⟩
  have hnw2:w∉({pt i₂,pt j₂}:Zf ℕ):=by
   simp only[Zx,Zj,not_or]
   exact⟨fun h=>hmod (by rw[h];exact hmodP i₂ hi2),fun h=>hmod (by rw[h];exact hmodP j₂ hj2)⟩
  have herase:({pt i₁,pt j₁}:Zf ℕ)={pt i₂,pt j₂}:=by
   have:=congrArg (fun s=>erase s w) heq
   simpa [erase_insert hnw1,erase_insert hnw2] using this
  have h1m:pt i₁∈({pt i₂,pt j₂}:Zf ℕ):=by rw[←herase];simp
  have h2m:pt i₂∈({pt i₁,pt j₁}:Zf ℕ):=by rw[herase];simp
  have h3m:pt j₁∈({pt i₂,pt j₂}:Zf ℕ):=by rw[←herase];simp
  have h4m:pt j₂∈({pt i₁,pt j₁}:Zf ℕ):=by rw[herase];simp
  simp only[Zx,Zj] at h1m h2m h3m h4m
  cases dir
  ·simp only[pt,Bool.false_eq_true,↓reduceIte] at h1m h2m h3m h4m hwb
   have hle1:j₁*d≤ b:=(Yc d (by omega:j₁≤ r-1)).trans hwb.2
   have hle2:j₂*d≤ b:=(Yc d (by omega:j₂≤ r-1)).trans hwb.2
   have hlt1:b-j₁*d< b-i₁*d:=by
    have:=Nat.mul_lt_mul_of_pos_right h1'.2 hd_pos;omega
   have hlt2:b-j₂*d< b-i₂*d:=by
    have:=Nat.mul_lt_mul_of_pos_right h2'.2 hd_pos;omega
   have ei:b-i₁*d=b-i₂*d:=by omega
   have ej:b-j₁*d=b-j₂*d:=by omega
   have hi1b:i₁*d≤ b:=(Yc d (by omega:i₁≤ r-1)).trans hwb.2
   have hi2b:i₂*d≤ b:=(Yc d (by omega:i₂≤ r-1)).trans hwb.2
   ext <;> dsimp
   ·exact Nat.eq_of_mul_eq_mul_right hd_pos (by omega)
   ·exact Nat.eq_of_mul_eq_mul_right hd_pos (by omega)
  ·simp only[pt,↓reduceIte] at h1m h2m h3m h4m
   have hlt1:b+i₁*d< b+j₁*d:=by
    have:=Nat.mul_lt_mul_of_pos_right h1'.2 hd_pos;omega
   have hlt2:b+i₂*d< b+j₂*d:=by
    have:=Nat.mul_lt_mul_of_pos_right h2'.2 hd_pos;omega
   have ei:b+i₁*d=b+i₂*d:=by omega
   have ej:b+j₁*d=b+j₂*d:=by omega
   ext <;> dsimp
   ·exact Nat.eq_of_mul_eq_mul_right hd_pos (by omega)
   ·exact Nat.eq_of_mul_eq_mul_right hd_pos (by omega)
 have hmaps_bp:Set.MapsTo (fun z:ℕ × ℕ=>({w,pt z.1,pt z.2}:Zf ℕ))
   (BadPairs:Set (ℕ × ℕ)) (((Qb S).filter (fun t=>w∈t/\t.erase w⊆P)):Set (Zf ℕ)):=by
  intro ⟨i,j⟩ hij;obtain⟨hAC,hnotG⟩:=Ye.mp (Zc.mp hij);obtain⟨hCC,hlt⟩:=Za.mp hAC;obtain⟨hiC,hjC⟩:=Zh.mp hCC;have hiR:=mem_range.mp (Za.mp hiC).1;have hjR:=mem_range.mp (Za.mp hjC).1
  have hbad:Qk S {w,pt i,pt j}:=by
   by_contra hnb;obtain⟨p₀,hp₀,m1,m2⟩:=hgood_aligned i hiC j hjC hlt hnb
   exact hnotG (Za.mpr ⟨Zh.mpr
    ⟨mem_range.mpr hiR,mem_range.mpr hjR⟩,hlt,p₀,hp₀,m1,m2⟩)
  refine Zc.mpr (Za.mpr ⟨(Qh S _).mpr hbad,by simp,?_⟩)
  intro x hx;obtain⟨hxw,hxin⟩:=Zw.mp hx;simp only[Zx,Zj] at hxin
  rcases hxin with rfl|rfl|rfl
  ·exact absurd rfl hxw
  ·exact hmemP i hiR
  ·exact hmemP j hjR
 have hbp_le:BadPairs.card≤((Qb S).filter (fun t=>w∈t/\t.erase w⊆P)).card :=card_le_card_of_injOn _ hmaps_bp hinj_bp
 have hGood_le:(GoodPairs.card:ℝ)≤(3/8:ℝ)*(r:ℝ)^2+(r:ℝ)*(log (r:ℝ)+2) :=Wy r (by omega) Pset (Zl _ _) res
 have hlog_le:log (r:ℝ)≤(r:ℝ)/25-2:=by
  have hrR:(2500:ℝ)≤(r:ℝ):=by exact_mod_cast hr_big
  have hsq_pos:0< Real.sqrt (r:ℝ):=Real.sqrt_pos.mpr (by linarith)
  have hlog_sq:log (r:ℝ)=2*log (Real.sqrt (r:ℝ)):=by
   rw[Real.log_sqrt (by linarith)];ring
  have hle1:log (Real.sqrt (r:ℝ))≤ Real.sqrt (r:ℝ)-1 :=Real.log_le_sub_one_of_pos hsq_pos
  have hsq_le:Real.sqrt (r:ℝ)≤(r:ℝ)/50:=by
   rw[Real.sqrt_le_left (by linarith)];nlinarith
  linarith
 have hBad_ge:(AllClean.card:ℝ)-(GoodPairs.card:ℝ)≤(BadPairs.card:ℝ):=by
  have h1:AllClean.card≤ BadPairs.card+GoodPairs.card:=by have hs:BadPairs.card+(AllClean∩GoodPairs).card=AllClean.card :=card_sdiff_add_card_inter AllClean GoodPairs;have hi:(AllClean∩GoodPairs).card≤ GoodPairs.card :=Zm Yg;omega
  have h1R:(AllClean.card:ℝ)≤(BadPairs.card:ℝ)+(GoodPairs.card:ℝ):=by exact_mod_cast h1
  linarith
 have hAC_ge:((r-q:ℕ):ℝ)*(((r-q:ℕ):ℝ)-1)/2≤(AllClean.card:ℝ):=by
  have h1:(r-q)*(r-q-1)≤2*AllClean.card:=by rw[hAllClean];exact Nat.mul_le_mul hClean_card (Nat.sub_le_sub_right hClean_card 1)
  have h1R:((r-q:ℕ):ℝ)*((r-q-1:ℕ):ℝ)≤2*(AllClean.card:ℝ):=by exact_mod_cast h1
  have hsub1:((r-q-1:ℕ):ℝ)=((r-q:ℕ):ℝ)-1:=by
   rw[Nat.cast_sub (by omega)];simp
  rw[hsub1] at h1R;linarith
 have hp_le_m:p≤ m:=hPcard ▸ Zm hPS
 have hrq_R:((r-q:ℕ):ℝ)=(r:ℝ)-(q:ℝ):=Nat.cast_sub (by omega)
 have hm_eq:(m:ℝ)=(p:ℝ)+(q:ℝ):=by exact_mod_cast (by omega:m=p+q)
 have hq_lt:100*(q:ℝ)<(m:ℝ):=by exact_mod_cast hq2
 have hr_R:(2500:ℝ)≤(r:ℝ):=by exact_mod_cast hr_big
 have h2r:(p:ℝ)≤2*(r:ℝ)+1:=by exact_mod_cast hp_le_2r
 have hbp_R:(BadPairs.card:ℝ)≤(((Qb S).filter (fun t=>w∈t/\t.erase w⊆P)).card:ℝ):=by exact_mod_cast hbp_le
 have hfinalR:(m:ℝ)^2≤100*(((Qb S).filter (fun t=>w∈t/\t.erase w⊆P)).card:ℝ):=by nlinarith only[hGood_le,hlog_le,hBad_ge,hAC_ge,hrq_R,hm_eq,hq_lt,hr_R,h2r,hbp_R,Nat.cast_nonneg (α:=ℝ) q]
 exact_mod_cast hfinalR

end Szabo272
