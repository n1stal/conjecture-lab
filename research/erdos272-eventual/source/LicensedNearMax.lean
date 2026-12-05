/- Independent licensed near-maximum adapter.

Parts of the proof of Xc, Vb and Vg below are modified from the Apache-2.0
licensed November 2026 Left to Solve proof of Szabó's asymptotic theorem,
credited by its repository to @gdyan2022. Original path
proofs/Erdos272.erdos_272.variants.szabo.lean, exact source SHA256
8035b4e8e8c9713c6f793037018b3e39b9783483cb53ff2be21c933cfc2b49a6.
Preserve the original LICENSE and immutable commit attribution with any
distributed derivative. No JenW1N / unlicensed strong prior is imported.

New work: strict numerical margin in every nonempty no-interval branch
(0.499 rather than 0.5), and concentration for arbitrary near-maximum
actual admissible families, without using their maximality or a proxy AP
definition in the admissibility predicate.
Generated reproducibly by prepare-licensed-near-max.py.
-/
module
public import LicensedWitnessBridge

@[expose] public section
namespace Erdos272Licensed
open Finset Filter Asymptotics Szabo272
open Real (log)
private abbrev Zt:=Erdos272.IsArithInterSet
private abbrev Zf:=Finset
private theorem Za {α:Type*} {s:Finset α} {p:α->Prop} [DecidablePred p] {a:α}:a∈s.filter p↔a∈s/\p a:=Finset.mem_filter
private theorem Zb {α:Type*} [Preorder α] [LocallyFiniteOrder α] {a b x:α}:x∈Finset.Icc a b↔a≤ x/\x≤ b:=Finset.mem_Icc
private theorem Zd {α:Type*} [DecidableEq α] {a:α} {s t:Finset α}:a∈s∪t↔a∈s\/a∈t:=Finset.mem_union
private theorem Ze {α:Type*} [DecidableEq α] {a:α} {s:Finset α} (t:Finset α):a∈s->a∈s∪t:=Finset.mem_union_left t
private theorem Zg {α:Type*} [DecidableEq α] {a:α} (s:Finset α) {t:Finset α}:a∈t->a∈s∪t:=Finset.mem_union_right s
private theorem Zi {α β:Type*} [DecidableEq β] {f:α->β} {s:Finset α} {b:β}:b∈s.image f↔∃ a∈s,f a=b:=Finset.mem_image
private theorem Zk {α:Type*} {s t:Finset α}:Disjoint s t↔∀ ⦃a⦄,a∈s->a∉t:=Finset.disjoint_left
private theorem Zl {α:Type*} (p:α->Prop) [DecidablePred p] (s:Finset α):s.filter p⊆s:=Finset.filter_subset p s
private theorem Zn {α:Type*} [DecidableEq α] {a:α} {s t:Finset α}:a∈s∩t↔a∈s/\a∈t:=Finset.mem_inter
private theorem Zo {a b c:ℝ} (h:a≤ b) (hc:0≤ c):a*c≤ b*c:=mul_le_mul_of_nonneg_right h hc
private theorem Zp {a b c:ℝ} (h:b≤ c) (ha:0≤ a):a*b≤ a*c:=mul_le_mul_of_nonneg_left h ha
private theorem Zq {α:Type*} [DecidableEq α] {s t:Finset α} (h:Disjoint s t):(s∪t).card=s.card+t.card:=Finset.card_union_of_disjoint h
private theorem Zr {α:Type*} [DecidableEq α] {s₁ s₂:Finset α}:s₁⊆s₁∪s₂:=Finset.subset_union_left
private theorem Zs {α:Type*} [DecidableEq α] {s₁ s₂:Finset α}:s₂⊆s₁∪s₂:=Finset.subset_union_right
private theorem Zu {α:Type*} [DecidableEq α] {s₁ s₂ s₃:Finset α}:s₁⊆s₃->s₂⊆s₃->s₁∪s₂⊆s₃:=Finset.union_subset
private theorem Zw {α:Type*} [DecidableEq α] {a b:α} {s:Finset α}:a∈s.erase b↔a≠b/\a∈s:=Finset.mem_erase
private theorem Zy {α:Type*} {s t:Finset α}:s∈t.powerset↔s⊆t:=Finset.mem_powerset
private theorem Yb {α:Type*} [DecidableEq α] {s t:Finset α} (h:s⊆t):(t \ s).card+s.card=t.card:=Finset.card_sdiff_add_card_eq_card h
private theorem Yc {a b:ℕ} (k:ℕ) (h:a≤ b):a*k≤ b*k:=Nat.mul_le_mul_right k h
private theorem Ym {α:Type*} [LinearOrder α] (a b:α):a≤ max a b:=le_max_left a b

/-- Uniform strict low-density gate. -/
lemma VxStrict {m:ℝ} (h0:0≤m) (h1:m≤19/100) :
    (m-m^2/2)+(1-m)^2/4+129/800≤499/1000:=by
 have hp:=mul_nonneg (sub_nonneg.mpr h1)
   (show 0≤1/2-((19/100:ℝ)+m)/4 by linarith)
 nlinarith only [hp,h0]

/-- Strict leading coefficient in the one-sided, non-unit-step branch.
All constants and polynomial comparisons are rational and exact. -/
lemma VwStrict (d₀:ℕ) (hd₀:d₀∈Icc 2 5) {mb y g:ℝ}
  (hmb:19/100≤mb) (hy:0≤y) (hg:0≤g)
  (hpack:(d₀:ℝ)*mb+y≤(if d₀=2 then 1 else 101/100)) :
  let core:=max ((mb-mb^2/2)+(max 0 (((d₀:ℝ)-1)*y-g))^2/(4*(d₀:ℝ)-2))
          (y-y^2-g*y)
  core+129/800≤499/1000 ∨
  (d₀=2 /\ core+(645/1000)*(1-y)*y+57/1000≤499/1000):=by
 intro core
 have hmem:d₀=2 ∨ d₀=3 ∨ d₀=4 ∨ d₀=5:=by have h:=Zb.mp hd₀;omega
 have hy_sub:y-y^2-g*y≤ y-y^2:=by nlinarith only [mul_nonneg hg hy]
 have hA_le:max 0 (((d₀:ℝ)-1)*y-g)≤((d₀:ℝ)-1)*y:=by
  have hd:(1:ℝ)≤(d₀:ℝ):=by exact_mod_cast (by have:=(Zb.mp hd₀).1;omega:1≤ d₀)
  exact max_le (mul_nonneg (sub_nonneg.mpr hd) hy) (by linarith)
 have hA_sq:(max 0 (((d₀:ℝ)-1)*y-g))^2≤(((d₀:ℝ)-1)*y)^2 :=
  pow_le_pow_left₀ (Ym _ _) hA_le 2
 have hmb0:0≤mb:=by linarith
 have hB: y-y^2-g*y+129/800≤(499/1000:ℝ):=by
  nlinarith only [hy_sub,sq_nonneg (y-1/2)]
 rcases hmem with rfl|rfl|rfl|rfl
 ·norm_num at hpack hA_sq
  have hcore_eq:core=max ((mb-mb^2/2)+(max 0 (y-g))^2/6) (y-y^2-g*y):=by dsimp only[core];norm_num
  by_cases hmb36:mb≤36/100
  ·left
   have hyPack:y≤1-2*mb:=by linarith only [hpack]
   have hySq:y^2≤(1-2*mb)^2:=pow_le_pow_left₀ hy hyPack 2
   have hmbSq:mb^2≤(36/100:ℝ)^2:=pow_le_pow_left₀ hmb0 hmb36 2
   have h1:(mb-mb^2/2)+(max 0 (y-g))^2/6+129/800≤(499/1000:ℝ):=by
    nlinarith only [hA_sq,hySq,hmbSq,hmb36]
   rw[hcore_eq]
   have hmax:max ((mb-mb^2/2)+(max 0 (y-g))^2/6) (y-y^2-g*y)≤499/1000-129/800 :=max_le (by linarith) (by linarith)
   linarith
  ·right;refine⟨rfl,?_⟩
   have hgt:(36/100:ℝ)<mb:=lt_of_not_ge hmb36
   have hy28:y≤28/100:=by linarith only [hpack,hgt]
   have hmub:mb≤(1-y)/2:=by linarith only [hpack]
   have hmono:mb-mb^2/2≤(1-y)/2-((1-y)/2)^2/2:=by
    have hp:=mul_nonneg (sub_nonneg.mpr hmub)
      (show 0≤1-((1-y)/2+mb)/2 by linarith only [hmub,hy])
    nlinarith only [hp]
   have hyMono:(395/1000:ℝ)*y-(181/300:ℝ)*y^2≤
      (395/1000:ℝ)*(28/100)-(181/300:ℝ)*(28/100)^2:=by
    have hp:=mul_nonneg (sub_nonneg.mpr hy28)
      (show 0≤(395/1000:ℝ)-(181/300:ℝ)*(28/100+y) by linarith only [hy28])
    nlinarith only [hp]
   have h1:(mb-mb^2/2)+(max 0 (y-g))^2/6+(645/1000)*(1-y)*y+57/1000≤(499/1000:ℝ):=by
    nlinarith only [hA_sq,hmono,hyMono]
   have hyMono2:y-y^2≤(28/100:ℝ)-(28/100:ℝ)^2:=by
    have hp:=mul_nonneg (sub_nonneg.mpr hy28)
      (show 0≤1-y-28/100 by linarith only [hy28])
    nlinarith only [hp]
   have h2:(y-y^2-g*y)+(645/1000)*(1-y)*y+57/1000≤(499/1000:ℝ):=by
    nlinarith only [hy_sub,hyMono2]
   rw[hcore_eq]
   have hmax:max ((mb-mb^2/2)+(max 0 (y-g))^2/6) (y-y^2-g*y) ≤499/1000-((645/1000)*(1-y)*y+57/1000) :=max_le (by linarith) (by linarith)
   linarith
 ·left
  norm_num at hpack hA_sq
  have hcore_eq:core=max ((mb-mb^2/2)+(max 0 (2*y-g))^2/10) (y-y^2-g*y):=by dsimp only[core];norm_num
  have hyPack:y≤101/100-3*mb:=by linarith only [hpack]
  have hySq:y^2≤(101/100-3*mb)^2:=pow_le_pow_left₀ hy hyPack 2
  have hmbU:mb≤101/300:=by linarith only [hpack,hy]
  have hsec:=mul_nonneg (sub_nonneg.mpr hmb) (sub_nonneg.mpr hmbU)
  have h1:(mb-mb^2/2)+(max 0 (2*y-g))^2/10+129/800≤(499/1000:ℝ):=by
   nlinarith only [hA_sq,hySq,hsec,hmb,hmbU]
  rw[hcore_eq]
  have hh:max ((mb-mb^2/2)+(max 0 (2*y-g))^2/10) (y-y^2-g*y)≤499/1000-129/800 :=max_le (by linarith) (by linarith)
  linarith
 ·left
  norm_num at hpack hA_sq
  have hcore_eq:core=max ((mb-mb^2/2)+(max 0 (3*y-g))^2/14) (y-y^2-g*y):=by dsimp only[core];norm_num
  have hyPack:y≤101/100-4*mb:=by linarith only [hpack]
  have hySq:y^2≤(101/100-4*mb)^2:=pow_le_pow_left₀ hy hyPack 2
  have hmbU:mb≤101/400:=by linarith only [hpack,hy]
  have hsec:=mul_nonneg (sub_nonneg.mpr hmb) (sub_nonneg.mpr hmbU)
  have h1:(mb-mb^2/2)+(max 0 (3*y-g))^2/14+129/800≤(499/1000:ℝ):=by
   nlinarith only [hA_sq,hySq,hsec,hmb,hmbU]
  rw[hcore_eq]
  have hh:max ((mb-mb^2/2)+(max 0 (3*y-g))^2/14) (y-y^2-g*y)≤499/1000-129/800 :=max_le (by linarith) (by linarith)
  linarith
 ·left
  norm_num at hpack hA_sq
  have hcore_eq:core=max ((mb-mb^2/2)+(max 0 (4*y-g))^2/18) (y-y^2-g*y):=by dsimp only[core];norm_num
  have hyPack:y≤101/100-5*mb:=by linarith only [hpack]
  have hySq:y^2≤(101/100-5*mb)^2:=pow_le_pow_left₀ hy hyPack 2
  have hmbU:mb≤101/500:=by linarith only [hpack,hy]
  have hsec:=mul_nonneg (sub_nonneg.mpr hmb) (sub_nonneg.mpr hmbU)
  have h1:(mb-mb^2/2)+(max 0 (4*y-g))^2/18+129/800≤(499/1000:ℝ):=by
   nlinarith only [hA_sq,hySq,hsec,hmb,hmbU]
  rw[hcore_eq]
  have hh:max ((mb-mb^2/2)+(max 0 (4*y-g))^2/18) (y-y^2-g*y)≤499/1000-129/800 :=max_le (by linarith) (by linarith)
  linarith

lemma XcStrict (N c:ℕ) (hN:1000≤ N) (hc:c∈Icc 1 N)
  (Q_c P_c P_nc:Zf (Zf ℕ)) (B:Zf ℕ)
  (hF:Zt N (Q_c∪P_c∪P_nc))
  (hdisjQP:Disjoint Q_c P_c) (_hdisjQN:Disjoint Q_c P_nc) (hdisjPN:Disjoint P_c P_nc)
  (hQc:∀ S∈Q_c,¬ IsAP S/\c∈S)
  (hPc:∀ A∈P_c,IsAP A/\2≤ A.card/\c∈A)
  (hPnc:∀ A∈P_nc,IsAP A/\2≤ A.card/\c∉A ∧
   apStep A∈Icc 2 5/\(19/100:ℝ)*(N:ℝ)≤(A.card:ℝ))
  (hB:B∈P_nc) (hBL:B⊆Icc 1 (c-1)) :
  (Q_c.card:ℝ)+(P_c.card:ℝ)+(P_nc.card:ℝ) ≤(499/1000:ℝ)*(N:ℝ)^2+500*(N:ℝ)*(log (N:ℝ)+2)^2 +8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5):=by
 classical
 have hN1:1≤ N:=by omega
 have hNpos:(0:ℝ)<(N:ℝ):=by exact_mod_cast (by omega:0< N)
 have hcN:=(Zb.mp hc).2
 have hlog0:0≤ log (N:ℝ):=Real.log_nonneg (by exact_mod_cast hN1)
 have hlog2_ge:(2:ℝ)≤ log (N:ℝ)+2:=by linarith
 have hLsq:log (N:ℝ)+2≤(log (N:ℝ)+2)^2:=by nlinarith only [hlog2_ge]
 have h1sq:(1:ℝ)≤(log (N:ℝ)+2)^2:=by nlinarith only [hlog2_ge]
 have hsubB:B⊆Icc 1 N:=Zy.mp (hF.1 (Zg _ hB));have hBspec:=hPnc B hB;set d₀:=apStep B;obtain⟨hd₀1,-,L_s,m_b,hmb2,hBcard,hBseq⟩:=Qg hsubB hBspec.1 hBspec.2.1;have hd₀_Icc:d₀∈Icc 2 5:=hBspec.2.2.2.1
 have hL1:1≤ L_s:=(Zb.mp (hBL ((hBseq L_s).mpr ⟨0,by omega,by simp⟩))).1
 have hR_le:L_s+(m_b-1)*d₀≤ c-1 :=(Zb.mp (hBL ((hBseq _).mpr ⟨m_b-1,by omega,rfl⟩))).2
 have hRc:L_s+(m_b-1)*d₀< c:=by omega
 set R_s:=L_s+(m_b-1)*d₀
 set P1_c:=P_c.filter (fun A=>apStep A=1)
 set P2_c:=P_c.filter (fun A=>2≤ apStep A)
 have hPc_part:P_c.card=P1_c.card+P2_c.card:=by
  have hdisj:Disjoint P1_c P2_c:=by
   rw[Zk];intro A h1 h2
   have:=(Za.mp h1).2;have:=(Za.mp h2).2;omega
  rw[←Zq hdisj];congr 1;ext A;simp only[P1_c,P2_c,Zd,Za]
  constructor
  ·intro hA
   have h1:=(Qg (Zy.mp (hF.1 (Ze _ (Zg _ hA))))
    (hPc A hA).1 (hPc A hA).2.1).1
   rcases Nat.eq_or_lt_of_le h1 with h|h
   ·exact Or.inl ⟨hA,h.symm⟩
   ·exact Or.inr ⟨hA,h⟩
  ·rintro (⟨hA,_⟩|⟨hA,_⟩) <;> exact hA
 have hB_erase:B⊆(Icc 1 N).erase c:=fun x hx =>
  Zw.mpr ⟨fun h=>hBspec.2.2.1 (h ▸ hx),hsubB hx⟩
 have hQc_hit:∀ S∈Q_c,(S∩B).Nonempty:=fun S hS =>
  Qe hF (Ze _ (Ze _ hS)) (Zg _ hB)
   (fun h=>hBspec.2.2.1 (h ▸ (hQc S hS).2))
 have hPc_hit:∀ A∈P_c,(A∩B).Nonempty:=fun A hA =>
  Qe hF (Ze _ (Zg _ hA)) (Zg _ hB)
   (fun h=>hBspec.2.2.1 (h ▸ (hPc A hA).2.2))
 have hQ_sub:Zt N Q_c :=Qd hF ((Zr).trans Zr)
 have hP1Q_sub:Zt N (P1_c∪Q_c):=by
  refine Qd hF (Zu ?_ ?_)
  ·exact ((Zl _ _).trans Zs).trans Zr
  ·exact Zr.trans Zr
 have hP1Q_disj:Disjoint P1_c Q_c :=(Finset.disjoint_of_subset_left (Zl _ _) hdisjQP.symm)
 have hstep_bd:=Xd N c L_s d₀ m_b hN1 hc hd₀1 (by omega) hL1 hRc B hBseq
  P1_c Q_c hP1Q_sub hP1Q_disj
  (fun A hA=>by
   obtain⟨hA',h1⟩:=Za.mp hA;exact⟨(hPc A hA').1,(hPc A hA').2.1,(hPc A hA').2.2,h1⟩)
  (fun A hA=>hPc_hit A (Za.mp hA).1) hQc
 have hnonhit:=Qw N c hN1 Q_c B hQ_sub (fun S hS=>(hQc S hS).1)
  (fun S hS=>(hQc S hS).2) hB_erase hQc_hit
 have hQ_split:(Q_c.card:ℝ)=((Qa c B Q_c).card:ℝ)+((Q_c \ Qa c B Q_c).card:ℝ):=by
  have:=Yb (Qx c B Q_c)
  exact_mod_cast (by omega:Q_c.card=(Qa c B Q_c).card+(Q_c \ Qa c B Q_c).card)
 set mb:ℝ:=(m_b:ℝ)/(N:ℝ);set g:ℝ:=((c-R_s:ℕ):ℝ)/(N:ℝ);set y:ℝ:=((N-c:ℕ):ℝ)/(N:ℝ)
 set core:ℝ:=max ((mb-mb^2/2)+(max 0 (((d₀:ℝ)-1)*y-g))^2/(4*(d₀:ℝ)-2))
           (y-y^2-g*y)
 have hQP1:(Q_c.card:ℝ)+(P1_c.card:ℝ) ≤ core*(N:ℝ)^2+12*(d₀:ℝ)*(N:ℝ)+8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5):=by dsimp only[core,mb,g,y,R_s] at hstep_bd ⊢;linarith
 have hmb_ge:19/100≤ mb:=by dsimp only[mb];rw[le_div_iff₀ hNpos,←hBcard];exact hBspec.2.2.2.2
 have hy_nn:0≤ y:=by positivity
 have hg_nn:0≤ g:=by positivity
 have hpack_nat:d₀*m_b+(N-c)≤ N+d₀-2:=by
  have hmul:(m_b-1)*d₀+d₀=m_b*d₀:=by
   have:(m_b-1+1)*d₀=(m_b-1)*d₀+d₀:=by rw[Nat.add_mul,one_mul]
   rw[Nat.sub_add_cancel (by omega:1≤ m_b)] at this;exact this.symm
  have:d₀*m_b=m_b*d₀:=Nat.mul_comm d₀ m_b
  have hd2:=(Zb.mp hd₀_Icc).1;omega
 have hpack:(d₀:ℝ)*mb+y≤ if d₀=2 then 1 else 101/100:=by
  split_ifs with hd2
  ·rw[hd2] at hpack_nat ⊢
   have hle:(2*m_b+(N-c):ℕ)≤ N:=by omega
   have hleR:2*(m_b:ℝ)+((N-c:ℕ):ℝ)≤(N:ℝ):=by exact_mod_cast hle
   dsimp only[mb,y];rw[Nat.cast_ofNat]
   have:(2:ℝ)*((m_b:ℝ)/(N:ℝ))+((N-c:ℕ):ℝ)/(N:ℝ) =(2*(m_b:ℝ)+((N-c:ℕ):ℝ))/(N:ℝ):=by ring
   rw[this,div_le_one hNpos];exact hleR
  ·have hd5:=(Zb.mp hd₀_Icc).2
   have hle:d₀*m_b+(N-c)≤ N+3:=by omega
   have hleR:(d₀:ℝ)*(m_b:ℝ)+((N-c:ℕ):ℝ)≤(N:ℝ)+3:=by exact_mod_cast hle
   have hN1000:(1000:ℝ)≤(N:ℝ):=by exact_mod_cast hN
   dsimp only[mb,y]
   have:(d₀:ℝ)*((m_b:ℝ)/(N:ℝ))+((N-c:ℕ):ℝ)/(N:ℝ) =((d₀:ℝ)*(m_b:ℝ)+((N-c:ℕ):ℝ))/(N:ℝ):=by ring
   rw[this,div_le_iff₀ hNpos];linarith
 have hd0_le5:(d₀:ℝ)≤5:=by exact_mod_cast (Zb.mp hd₀_Icc).2
 rcases VwStrict d₀ hd₀_Icc hmb_ge hy_nn hg_nn hpack with hineq|⟨-,hineq⟩
 ·have hP2N_disj:Disjoint P2_c P_nc :=Finset.disjoint_of_subset_left (Zl _ _) hdisjPN
  have hP2N_sub:Zt N (P2_c∪P_nc) :=Qd hF (Zu
    (((Zl _ _).trans Zs).trans Zr)
    Zs)
  have hP2N_bd:=Wz N hN1 (P2_c∪P_nc) hP2N_sub (fun A hA=>by
   rcases Zd.mp hA with h1|h2
   ·obtain⟨hA',hst⟩:=Za.mp h1
    exact⟨(hPc A hA').1,(hPc A hA').2.1,hst⟩
   ·exact⟨(hPnc A h2).1,(hPnc A h2).2.1,(Zb.mp (hPnc A h2).2.2.2.1).1⟩)
  rw[Zq hP2N_disj,Nat.cast_add] at hP2N_bd
  have hPcR:(P_c.card:ℝ)=(P1_c.card:ℝ)+(P2_c.card:ℝ):=by exact_mod_cast hPc_part
  have herr:12*(d₀:ℝ)*(N:ℝ)+12*(N:ℝ)*(log (N:ℝ)+2) ≤500*(N:ℝ)*(log (N:ℝ)+2)^2:=by nlinarith only [hNpos,hd0_le5,hLsq,h1sq]
  have hmain:(core+129/800)*(N:ℝ)^2≤(499/1000:ℝ)*(N:ℝ)^2:=by
   exact Zo hineq (sq_nonneg _)
  linarith only [hPcR,hQP1,hP2N_bd,herr,hmain]
 ·have hPc_left:∀ A∈P_c,∃ z∈A,z≤ R_s:=fun A hA=>by
   obtain⟨z,hz⟩:=hPc_hit A hA;obtain⟨i,hi,rfl⟩:=(hBseq z).mp (Zn.mp hz).2
   have hmul:i*d₀≤(m_b-1)*d₀:=Yc d₀ (by omega)
   exact⟨L_s+i*d₀,(Zn.mp hz).1,by dsimp only[R_s];omega⟩
  have hP2c_bd:=(Xh N c R_s hN1 hc hRc P_c
   (fun A hA=>Zy.mp (hF.1 (Ze _ (Zg _ hA))))
   hPc hPc_left).2.1
  have hP2c_y:(P2_c.card:ℝ)≤(645/1000:ℝ)*(1-y)*y*(N:ℝ)^2 +4*(N:ℝ)*(log (N:ℝ)+2):=by
   have hRc_le:(R_s:ℝ)≤(c:ℝ):=by exact_mod_cast (by omega:R_s≤ c)
   have h1my:(1-y)*y*(N:ℝ)^2=(c:ℝ)*((N-c:ℕ):ℝ):=by dsimp only[y];rw[Nat.cast_sub hcN];field_simp;ring
   have hprod:(R_s:ℝ)*((N-c:ℕ):ℝ)≤(c:ℝ)*((N-c:ℕ):ℝ) :=Zo hRc_le (by positivity)
   linarith only [hP2c_bd,h1my,hprod]
  have hPnc_bd:(P_nc.card:ℝ)≤(57/1000:ℝ)*(N:ℝ)^2+32*(N:ℝ):=by
   set m0:=Nat.ceil ((19/100:ℝ)*(N:ℝ))
   have hm0_le:∀ A∈P_nc,m0≤ A.card:=fun A hA=>Nat.ceil_le.mpr (hPnc A hA).2.2.2.2
   have hraw:=Wg N 2 5 m0 hN1 (by omega) P_nc
    (Qd hF Zs)
    (fun A hA=>⟨(hPnc A hA).1,(hPnc A hA).2.1,hm0_le A hA,(hPnc A hA).2.2.2.1⟩)
   have hm0_ge:(19/100:ℝ)≤(m0:ℝ)/(N:ℝ):=by rw[le_div_iff₀ hNpos];exact Nat.le_ceil _
   have hsum_le:∑ d∈Icc (2:ℕ) 5,fInt (1/(d:ℝ)) ((m0:ℝ)/(N:ℝ))≤57/1000 :=(Finset.sum_le_sum fun d _=>Wb (by norm_num) hm0_ge (by positivity)).trans Vp
   have hcast4:((5+1-2:ℕ):ℝ)=4:=by norm_num
   rw[hcast4] at hraw;have hmul:=Zo hsum_le (sq_nonneg (N:ℝ));linarith only [hraw,hmul]
  have hPcR:(P_c.card:ℝ)=(P1_c.card:ℝ)+(P2_c.card:ℝ):=by exact_mod_cast hPc_part
  have herr:12*(d₀:ℝ)*(N:ℝ)+4*(N:ℝ)*(log (N:ℝ)+2)+32*(N:ℝ) ≤500*(N:ℝ)*(log (N:ℝ)+2)^2:=by nlinarith only [hNpos,hd0_le5,hLsq,h1sq]
  have hmain:(core+(645/1000)*(1-y)*y+57/1000)*(N:ℝ)^2≤(499/1000:ℝ)*(N:ℝ)^2:=by
   exact Zo hineq (sq_nonneg _)
  linarith only [hPcR,hQP1,hP2c_y,hPnc_bd,herr,hmain]

lemma VbNoInterval (N c:ℕ) (hN:1000≤ N) (hc:c∈Icc 1 N)
  (Q_c P_c P_nc:Zf (Zf ℕ))
  (hF:Zt N (Q_c∪P_c∪P_nc))
  (hdisjQP:Disjoint Q_c P_c) (hdisjQN:Disjoint Q_c P_nc) (hdisjPN:Disjoint P_c P_nc)
  (hQc:∀ S∈Q_c,¬ IsAP S/\c∈S)
  (hPc:∀ A∈P_c,IsAP A/\2≤ A.card/\c∈A)
  (hPnc:∀ A∈P_nc,IsAP A/\2≤ A.card/\c∉A)
  (hPnc_ne:P_nc.Nonempty)
  (hPnc_noStep:∀ A∈P_nc,apStep A≠1) :
  (Q_c.card:ℝ)+(P_c.card:ℝ)+(P_nc.card:ℝ) ≤(499/1000:ℝ)*(N:ℝ)^2+500*(N:ℝ)*(log (N:ℝ)+2)^2 +8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5):=by
 classical
 have hN1:1≤ N:=by omega
 have hNpos:(0:ℝ)<(N:ℝ):=by exact_mod_cast (by omega:0< N)
 have hlog0:0≤ log (N:ℝ):=Real.log_nonneg (by exact_mod_cast hN1)
 have hlog2_ge:(2:ℝ)≤ log (N:ℝ)+2:=by linarith
 have hLsq:log (N:ℝ)+2≤(log (N:ℝ)+2)^2:=by nlinarith only [hlog2_ge]
 have h1sq:(1:ℝ)≤(log (N:ℝ)+2)^2:=by nlinarith only [hlog2_ge]
 have hsubQ:∀ S∈Q_c,S⊆Icc 1 N:=fun S hS =>
  Zy.mp (hF.1 (Ze _ (Ze _ hS)))
 have hsubP:∀ A∈P_c,A⊆Icc 1 N:=fun A hA =>
  Zy.mp (hF.1 (Ze _ (Zg _ hA)))
 have hsubN:∀ A∈P_nc,A⊆Icc 1 N:=fun A hA =>
  Zy.mp (hF.1 (Zg _ hA))
 have hImg_ne:(P_nc.image card).Nonempty:=hPnc_ne.image _;set m_nat:=(P_nc.image card).min' hImg_ne;obtain⟨A_min,hAmin,hAmin_card⟩:=Zi.mp (min'_mem _ hImg_ne)
 have hm_le:∀ A∈P_nc,m_nat≤ A.card:=fun A hA =>
  min'_le _ _ (Zi.mpr ⟨A,hA,rfl⟩)
 by_cases hm_small:m_nat≤ N/12+1
 ·have hQ_sub:Zt N Q_c :=Qd hF (Zr.trans Zr)
  have hAmin_erase:A_min⊆(Icc 1 N).erase c:=fun x hx =>
   Zw.mpr ⟨fun h=>(hPnc A_min hAmin).2.2 (h ▸ hx),hsubN A_min hAmin hx⟩
  have hQc_hit:∀ S∈Q_c,(S∩A_min).Nonempty:=fun S hS =>
   Qe hF (Ze _ (Ze _ hS))
    (Zg _ hAmin) (fun h=>(hPnc A_min hAmin).2.2 (h ▸ (hQc S hS).2))
  have hQbd:=Q6 N c hN1 hc Q_c A_min hQ_sub (fun S hS=>(hQc S hS).1)
   (fun S hS=>(hQc S hS).2) hAmin_erase hQc_hit
  rw[hAmin_card] at hQbd
  have hPN_sub:Zt N (P_c∪P_nc) :=Qd hF (Zu
    (Zs.trans Zr) Zs)
  have hPbd:=X9 N hN1 (P_c∪P_nc) hPN_sub (fun A hA=>by
   rcases Zd.mp hA with h|h
   ·exact⟨(hPc A h).1,(hPc A h).2.1⟩
   ·exact⟨(hPnc A h).1,(hPnc A h).2.1⟩)
  rw[Zq hdisjPN,Nat.cast_add] at hPbd
  have hm_ub:(m_nat:ℝ)≤(85/1000:ℝ)*(N:ℝ):=by
   have h1:1000*m_nat≤85*N:=by omega
   have h1R:1000*(m_nat:ℝ)≤85*(N:ℝ):=by exact_mod_cast h1
   linarith
  have hQmain:(m_nat:ℝ)*(N:ℝ)-(m_nat:ℝ)^2/2≤(85/1000:ℝ)*(N:ℝ)^2:=by nlinarith[sq_nonneg (m_nat:ℝ)]
  have herr:12*(N:ℝ)*(log (N:ℝ)+2)≤500*(N:ℝ)*(log (N:ℝ)+2)^2:=by nlinarith only [hNpos,hLsq]
  have hmain:(85/1000:ℝ)*(N:ℝ)^2+(4125/10000:ℝ)*(N:ℝ)^2≤(499/1000:ℝ)*(N:ℝ)^2:=by nlinarith
  linarith only [hQbd,hPbd,hQmain,herr,hmain]
 set c':=N+1-c
 have hc':c'∈Icc 1 N:=by
  have:=Zb.mp hc;exact Zb.mpr ⟨by omega,by omega⟩
 have hR_eq:Ql N (Q_c∪P_c∪P_nc) =Ql N Q_c∪Ql N P_c∪Ql N P_nc:=by simp only[Ql,image_union]
 have hPnc_ge2:∀ A∈P_nc,2≤apStep A:=fun A hA=>by
  have h1:=(Qg (hsubN A hA) (hPnc A hA).1 (hPnc A hA).2.1).1
  have hne1:=hPnc_noStep A hA
  omega
 set m:ℝ:=(m_nat:ℝ)/(N:ℝ)
 by_cases hm19:m≤19/100
 ·
  set P1_c:=P_c.filter (fun A=>apStep A=1)
  set P2_c:=P_c.filter (fun A=>2≤ apStep A)
  have hPc_part:(P_c.card:ℝ)=(P1_c.card:ℝ)+(P2_c.card:ℝ):=by
   have hd:Disjoint P1_c P2_c:=by
    rw[Zk];intro A h1 h2
    have:=(Za.mp h1).2;have:=(Za.mp h2).2;omega
   have hu:P_c=P1_c∪P2_c:=by
    ext A;simp only[P1_c,P2_c,Zd,Za]
    constructor
    ·intro hA
     have h1:=(Qg (hsubP A hA) (hPc A hA).1 (hPc A hA).2.1).1
     rcases Nat.eq_or_lt_of_le h1 with h|h
     ·exact Or.inl ⟨hA,h.symm⟩
     ·exact Or.inr ⟨hA,h⟩
    ·rintro (⟨hA,_⟩|⟨hA,_⟩) <;> exact hA
   rw[hu,Zq hd,Nat.cast_add]
  have hP1Q_sub:Zt N (P1_c∪Q_c) :=Qd hF (Zu
    (((Zl _ _).trans Zs).trans Zr)
    (Zr.trans Zr))
  have hP1Q_disj:Disjoint P1_c Q_c :=Finset.disjoint_of_subset_left (Zl _ _) hdisjQP.symm
  have hAmin_erase:A_min⊆(Icc 1 N).erase c:=fun x hx =>
   Zw.mpr ⟨fun h=>(hPnc A_min hAmin).2.2 (h ▸ hx),hsubN A_min hAmin hx⟩
  have hQc_hit:∀ S∈Q_c,(S∩A_min).Nonempty:=fun S hS =>
   Qe hF (Ze _ (Ze _ hS))
    (Zg _ hAmin) (fun h=>(hPnc A_min hAmin).2.2 (h ▸ (hQc S hS).2))
  have ham:=Xn N c hN1 hc P1_c Q_c A_min hP1Q_sub hP1Q_disj
   (fun A hA=>by
    obtain⟨hA',h1⟩:=Za.mp hA;exact⟨(hPc A hA').1,(hPc A hA').2.1,(hPc A hA').2.2,h1⟩)
   hQc hAmin_erase
  have hQ_sub:Zt N Q_c :=Qd hF (Zr.trans Zr)
  have hnh:=Qw N c hN1 Q_c A_min hQ_sub (fun S hS=>(hQc S hS).1)
   (fun S hS=>(hQc S hS).2) hAmin_erase hQc_hit
  have hQs:(Q_c.card:ℝ)=((Qa c A_min Q_c).card:ℝ) +((Q_c \ Qa c A_min Q_c).card:ℝ):=by
   have:=Yb (Qx c A_min Q_c)
   exact_mod_cast (by omega:Q_c.card=(Qa c A_min Q_c).card+(Q_c \ Qa c A_min Q_c).card)
  rw[hAmin_card] at ham;have hP2N_disj:Disjoint P2_c P_nc :=Finset.disjoint_of_subset_left (Zl _ _) hdisjPN
  have hP2N_sub:Zt N (P2_c∪P_nc) :=Qd hF (Zu
    (((Zl _ _).trans Zs).trans Zr)
    Zs)
  have hP2N:=Wz N hN1 (P2_c∪P_nc) hP2N_sub (fun A hA=>by
   rcases Zd.mp hA with h1|h2
   ·obtain⟨hA',hst⟩:=Za.mp h1;exact⟨(hPc A hA').1,(hPc A hA').2.1,hst⟩
   ·exact⟨(hPnc A h2).1,(hPnc A h2).2.1,hPnc_ge2 A h2⟩)
  rw[Zq hP2N_disj,Nat.cast_add] at hP2N
  have heq:(m_nat:ℝ)*(N:ℝ)-(m_nat:ℝ)^2/2+((N:ℝ)-(m_nat:ℝ))^2/4 =((m-m^2/2)+(1-m)^2/4)*(N:ℝ)^2:=by dsimp only[m];field_simp
  have hineq:=VxStrict (by positivity) hm19
  have hmain:((m-m^2/2)+(1-m)^2/4+129/800)*(N:ℝ)^2≤(499/1000:ℝ)*(N:ℝ)^2:=by
   exact Zo hineq (sq_nonneg _)
  have herr:2*(N:ℝ)+12*(N:ℝ)*(log (N:ℝ)+2) ≤500*(N:ℝ)*(log (N:ℝ)+2)^2:=by nlinarith only [hNpos,hLsq,h1sq]
  linarith only [hPc_part,ham,hnh,hQs,hP2N,heq,hmain,herr]
 push Not at hm19
 have h19_nat:19*N<100*m_nat:=by
  have:(19:ℝ)*(N:ℝ)<100*(m_nat:ℝ):=by
   have:=(lt_div_iff₀ hNpos).mp (show (19/100:ℝ)<(m_nat:ℝ)/(N:ℝ) from hm19)
   linarith
  exact_mod_cast this
 have hPnc_Icc5:∀ A∈P_nc,apStep A∈Icc 2 5:=fun A hA =>
  Zb.mpr ⟨hPnc_ge2 A hA,Xp (hsubN A hA) (hPnc A hA).1 (hPnc A hA).2.1 (hm_le A hA) (by omega)⟩
 have hPnc_19:∀ A∈P_nc,(19/100:ℝ)*(N:ℝ)≤(A.card:ℝ):=fun A hA=>by
  have h1:(m_nat:ℝ)≤(A.card:ℝ):=by exact_mod_cast hm_le A hA
  have h2:(19/100:ℝ)*(N:ℝ)<(m_nat:ℝ):=(lt_div_iff₀ hNpos).mp hm19;linarith
 have hPnc_full_prop:∀ A∈P_nc,IsAP A/\2≤ A.card/\c∉A ∧
   apStep A∈Icc 2 5/\(19/100:ℝ)*(N:ℝ)≤(A.card:ℝ):=fun A hA =>
  ⟨(hPnc A hA).1,(hPnc A hA).2.1,(hPnc A hA).2.2,hPnc_Icc5 A hA,hPnc_19 A hA⟩
 have hCaseA_side:∀ B∈P_nc,B⊆Icc 1 (c-1)\/B⊆Icc (c+1) N →
   (Q_c.card:ℝ)+(P_c.card:ℝ)+(P_nc.card:ℝ) ≤(499/1000:ℝ)*(N:ℝ)^2+500*(N:ℝ)*(log (N:ℝ)+2)^2 +8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5):=by
  intro B hB hside
  rcases hside with hBL|hBR
  ·exact XcStrict N c hN hc Q_c P_c P_nc B hF hdisjQP hdisjQN hdisjPN
    hQc hPc hPnc_full_prop hB hBL
  ·have hF':Zt N (Ql N Q_c∪Ql N P_c∪Ql N P_nc):=by
    rw[←hR_eq];exact W1 hF
   have hbd':=XcStrict N c' hN hc'
    (Ql N Q_c) (Ql N P_c) (Ql N P_nc) (Qm N B)
    hF' (Q3 hsubQ hsubP hdisjQP)
    (Q3 hsubQ hsubN hdisjQN) (Q3 hsubP hsubN hdisjPN)
    (fun S' hS'=>by
     obtain⟨S,hS,rfl⟩:=Zi.mp hS';exact⟨mt (Q8 (hsubQ S hS)).mp (hQc S hS).1,(Q5 (hsubQ S hS) hc).mpr (hQc S hS).2⟩)
    (fun A' hA'=>by
     obtain⟨A,hA,rfl⟩:=Zi.mp hA'
     exact⟨(Q8 (hsubP A hA)).mpr (hPc A hA).1,
      by rw[Q9 (hsubP A hA)];exact (hPc A hA).2.1,
      (Q5 (hsubP A hA) hc).mpr (hPc A hA).2.2⟩)
    (fun A' hA'=>by
     obtain⟨A,hA,rfl⟩:=Zi.mp hA'
     exact⟨(Q8 (hsubN A hA)).mpr (hPnc A hA).1,
      by rw[Q9 (hsubN A hA)];exact (hPnc A hA).2.1,
      mt (Q5 (hsubN A hA) hc).mp (hPnc A hA).2.2,
      by rw[Xe (hsubN A hA) (hPnc A hA).1 (hPnc A hA).2.1];exact hPnc_Icc5 A hA,
      by rw[Q9 (hsubN A hA)];exact hPnc_19 A hA⟩)
    (Zi.mpr ⟨B,hB,rfl⟩) (Xg hc hBR)
   rw[Wi hsubQ,Wi hsubP,Wi hsubN] at hbd';exact hbd'
 by_cases hmod2:∃ B∈P_nc,apStep B=2/\∀ x∈B,x % 2≠c % 2
 ·obtain⟨B,hB,-,hBm⟩:=hmod2
  have hPQ_sub:Zt N (P_c∪Q_c) :=Qd hF (Zu
    (Zs.trans Zr)
    (Zr.trans Zr))
  have hB_erase:B⊆(Icc 1 N).erase c:=fun x hx =>
   Zw.mpr ⟨fun h=>(hPnc B hB).2.2 (h ▸ hx),hsubN B hB hx⟩
  have hq2:=Wv N c 2 hN1 hc le_rfl P_c Q_c B hPQ_sub hdisjQP.symm hPc hQc
   hB_erase hBm
   (fun A hA=>Qe hF (Ze _ (Zg _ hA))
    (Zg _ hB) (fun h=>(hPnc B hB).2.2 (h ▸ (hPc A hA).2.2)))
   (fun S hS=>Qe hF (Ze _ (Ze _ hS))
    (Zg _ hB) (fun h=>(hPnc B hB).2.2 (h ▸ (hQc S hS).2)))
  have hPnc_bd:(P_nc.card:ℝ)≤(57/1000:ℝ)*(N:ℝ)^2+32*(N:ℝ):=by
   have hraw:=Wg N 2 5 m_nat hN1 (by omega) P_nc
    (Qd hF Zs)
    (fun A hA=>⟨(hPnc A hA).1,(hPnc A hA).2.1,hm_le A hA,hPnc_Icc5 A hA⟩)
   have hsum_le:∑ d∈Icc (2:ℕ) 5,fInt (1/(d:ℝ)) m≤57/1000 :=(Finset.sum_le_sum fun d _=>Wb (by norm_num) hm19.le (by positivity)).trans Vp
   have h4:((5+1-2:ℕ):ℝ)=4:=by norm_num
   rw[h4] at hraw;dsimp only[m] at hsum_le;have hmul:=Zo hsum_le (sq_nonneg (N:ℝ));linarith only [hraw,hmul]
  have hmain:(1/2-1/(2*((2:ℕ):ℝ)^2)+57/1000)*(N:ℝ)^2≤(499/1000:ℝ)*(N:ℝ)^2:=by norm_num;nlinarith only [sq_nonneg (N:ℝ)]
  have herr:210*(N:ℝ)*(log (N:ℝ)+2)^2+32*(N:ℝ) ≤500*(N:ℝ)*(log (N:ℝ)+2)^2:=by nlinarith only [hNpos,h1sq]
  linarith only [hq2,hPnc_bd,hmain,herr]
 by_cases hst2:∃ B∈P_nc,apStep B=2
 ·obtain⟨B,hB,hB2⟩:=hst2
  have hBm:∀ x∈B,x % apStep B=c % apStep B:=by
   rw[hB2];intro x hx;by_contra hne
   have hall:∀ z∈B,z % 2≠c % 2:=fun z hz=>by
    have:=Xi (hsubN B hB) (hPnc B hB).1 (hPnc B hB).2.1 z hz x hx
    rw[hB2] at this;omega
   exact hmod2 ⟨B,hB,hB2,hall⟩
  exact hCaseA_side B hB (Wj (hsubN B hB) (hPnc B hB).1 (hPnc B hB).2.1 (hPnc B hB).2.2 hBm)
 have hPnc_Icc35:∀ A∈P_nc,apStep A∈Icc 3 5:=fun A hA=>by
  have h:=Zb.mp (hPnc_Icc5 A hA)
  have hne2:apStep A≠2:=fun h2=>hst2 ⟨A,hA,h2⟩
  exact Zb.mpr ⟨by omega,h.2⟩
 obtain⟨B,hB⟩:=hPnc_ne;set d₀:=apStep B;have hd₀35:=Zb.mp (hPnc_Icc35 B hB)
 by_cases hBm:∀ x∈B,x % d₀=c % d₀
 ·exact hCaseA_side B hB (Wj (hsubN B hB) (hPnc B hB).1 (hPnc B hB).2.1 (hPnc B hB).2.2 hBm)
 ·push Not at hBm
  obtain⟨x₀,hx₀,hx₀ne⟩:=hBm
  have hBne:∀ x∈B,x % d₀≠c % d₀:=fun x hx=>by
   have:=Xi (hsubN B hB) (hPnc B hB).1 (hPnc B hB).2.1 x hx x₀ hx₀
   exact fun h=>hx₀ne (this.symm.trans h)
  have hPQ_sub:Zt N (P_c∪Q_c) :=Qd hF (Zu
    (Zs.trans Zr)
    (Zr.trans Zr))
  have hB_erase:B⊆(Icc 1 N).erase c:=fun x hx =>
   Zw.mpr ⟨fun h=>(hPnc B hB).2.2 (h ▸ hx),hsubN B hB hx⟩
  have hqd:=Wv N c d₀ hN1 hc (by omega) P_c Q_c B hPQ_sub hdisjQP.symm hPc hQc
   hB_erase hBne
   (fun A hA=>Qe hF (Ze _ (Zg _ hA))
    (Zg _ hB) (fun h=>(hPnc B hB).2.2 (h ▸ (hPc A hA).2.2)))
   (fun S hS=>Qe hF (Ze _ (Ze _ hS))
    (Zg _ hB) (fun h=>(hPnc B hB).2.2 (h ▸ (hQc S hS).2)))
  have hPnc_bd:(P_nc.card:ℝ)≤(13/1000:ℝ)*(N:ℝ)^2+24*(N:ℝ):=by
   have hraw:=Wg N 3 5 m_nat hN1 (by omega) P_nc
    (Qd hF Zs)
    (fun A hA=>⟨(hPnc A hA).1,(hPnc A hA).2.1,hm_le A hA,hPnc_Icc35 A hA⟩)
   have hsum_le:∑ d∈Icc (3:ℕ) 5,fInt (1/(d:ℝ)) m≤13/1000 :=(Finset.sum_le_sum fun d _=>Wb (by norm_num) hm19.le (by positivity)).trans Kg
   have h3:((5+1-3:ℕ):ℝ)=3:=by norm_num
   rw[h3] at hraw;dsimp only[m] at hsum_le;have hmul:=Zo hsum_le (sq_nonneg (N:ℝ));linarith only [hraw,hmul]
  have hinv:(20/1000:ℝ)≤1/(2*(d₀:ℝ)^2):=by
   have hd5:(d₀:ℝ)≤5:=by exact_mod_cast hd₀35.2
   have hd0pos:(0:ℝ)<(d₀:ℝ):=by exact_mod_cast (by omega:0< d₀)
   have hpos:(0:ℝ)<2*(d₀:ℝ)^2:=by positivity
   rw[le_div_iff₀ hpos]
   have hs:=pow_le_pow_left₀ hd0pos.le hd5 2
   nlinarith only [hs]
  have hmain:(1/2-1/(2*(d₀:ℝ)^2)+13/1000)*(N:ℝ)^2≤(499/1000:ℝ)*(N:ℝ)^2:=by
   have hh:=mul_le_mul_of_nonneg_right hinv (sq_nonneg (N:ℝ))
   nlinarith only [hh,sq_nonneg (N:ℝ)]
  have herr:210*(N:ℝ)*(log (N:ℝ)+2)^2+24*(N:ℝ) ≤500*(N:ℝ)*(log (N:ℝ)+2)^2:=by nlinarith only [hNpos,h1sq]
  linarith only [hqd,hPnc_bd,hmain,herr]

/-- The four mutually exclusive row classes of the literal family. -/
noncomputable abbrev smallRows (F:Finset (Finset ℕ)):Finset (Finset ℕ):=by
 classical
 exact F.filter (fun S=>S.card≤1)
noncomputable abbrev apRows (F:Finset (Finset ℕ)):Finset (Finset ℕ):=by
 classical
 exact F.filter (fun S=>2≤S.card /\ IsAP S)
noncomputable abbrev smallCrookedRows (N:ℕ)(F:Finset (Finset ℕ)):Finset (Finset ℕ):=by
 classical
 exact F.filter (fun S=>2≤S.card /\ ¬IsAP S /\ S.card<Nat.ceil ((N:ℝ)^((2:ℝ)/3)))
noncomputable abbrev largeCrookedRows (N:ℕ)(F:Finset (Finset ℕ)):Finset (Finset ℕ):=by
 classical
 exact F.filter (fun S=>2≤S.card /\ ¬IsAP S /\ Nat.ceil ((N:ℝ)^((2:ℝ)/3))≤S.card)
noncomputable abbrev centeredAPRows (c:ℕ)(F:Finset (Finset ℕ)):Finset (Finset ℕ):=by
 classical
 exact (apRows F).filter (fun S=>c∈S)
noncomputable abbrev avoidingAPRows (c:ℕ)(F:Finset (Finset ℕ)):Finset (Finset ℕ):=by
 classical
 exact (apRows F).filter (fun S=>c∉S)

/-- Every sufficiently large near-extremizer has a center for all small
crooked rows. If it has a nonempty family of large AP rows avoiding that
center, at least one is an interval. The error bounds are uniform in F.
The actual admissibility predicate is the original formal-conjectures one.
-/
theorem licensed_near_max_structure :
  ∀ᶠ N:ℕ in Filter.atTop, ∀F:Finset (Finset ℕ),
   Erdos272.IsArithInterSet N F →
   (N:ℝ)^2/2-(N:ℝ)≤(F.card:ℝ) →
   ∃ c∈Icc 1 N,
    (∀ S∈smallCrookedRows N F,c∈S) ∧
    ((largeCrookedRows N F).card:ℝ)≤70*(N:ℝ)^((5:ℝ)/3) ∧
    ((smallRows F).card:ℝ)≤(N:ℝ)+1 ∧
    (F.card:ℝ)=((smallRows F).card:ℝ)+((centeredAPRows c F).card:ℝ)+
      ((avoidingAPRows c F).card:ℝ)+((smallCrookedRows N F).card:ℝ)+
      ((largeCrookedRows N F).card:ℝ) ∧
    ((avoidingAPRows c F).Nonempty →
      ∃ A∈avoidingAPRows c F,apStep A=1):=by
 classical
 have h1:∀ᶠ N:ℕ in Filter.atTop,1000≤ N:=Filter.eventually_ge_atTop 1000;have h2:∀ᶠ N:ℕ in Filter.atTop,5100^3≤ N:=Filter.eventually_ge_atTop (5100^3);have h3:=X3
 have h4:=Wr (ε:=(1:ℝ)/10) (by norm_num)
 have h5:=Qi (a:=(6:ℝ)/5) (b:=(5:ℝ)/3) (C:=50) (by norm_num)
 have h6:=Qi (a:=(7:ℝ)/5) (b:=(5:ℝ)/3) (C:=8*(512:ℝ)^6/10) (by norm_num)
 have h7:=Qi (a:=(1:ℝ)) (b:=(5:ℝ)/3) (C:=1) (by norm_num)
 have h8:=Qi (a:=(5:ℝ)/3) (b:=(2:ℝ)) (C:=1000000) (by norm_num)
 filter_upwards [h1,h2,h3,h4,h5,h6,h7,h8] with N hN1000 hN5100 hempty hlog h65 h75 h15 h532
 have hN1:1≤ N:=by omega
 have hNpos:(0:ℝ)<(N:ℝ):=by exact_mod_cast (by omega:0< N)
 intro F hF hnear
 set s:=Nat.ceil ((N:ℝ)^((2:ℝ)/3))
 set F_small:=smallRows F
 set P_big:=apRows F
 set Q_small:=smallCrookedRows N F
 set Q_large:=largeCrookedRows N F
 have hpart:(F.card:ℝ)=(F_small.card:ℝ)+(P_big.card:ℝ)+(Q_small.card:ℝ)+(Q_large.card:ℝ):=by
  have hd12:Disjoint F_small P_big:=by
   rw[Zk];intro S h1 h2
   have:=(Za.mp h1).2;have:=(Za.mp h2).2.1;omega
  have hd123:Disjoint (F_small∪P_big) Q_small:=by
   rw[Zk];intro S h1 h2;have hq:=(Za.mp h2).2
   rcases Zd.mp h1 with h|h
   ·have:=(Za.mp h).2;omega
   ·exact hq.2.1 (Za.mp h).2.2
  have hd1234:Disjoint (F_small∪P_big∪Q_small) Q_large:=by
   rw[Zk];intro S h1 h2;have hq:=(Za.mp h2).2
   rcases Zd.mp h1 with h12|h3
   ·rcases Zd.mp h12 with h1'|h2'
    ·have:=(Za.mp h1').2;omega
    ·exact hq.2.1 (Za.mp h2').2.2
   ·have:=(Za.mp h3).2.2.2;omega
  have hu:F=F_small∪P_big∪Q_small∪Q_large:=by
   ext S;simp only[F_small,P_big,Q_small,Q_large,smallRows,apRows,smallCrookedRows,largeCrookedRows,Zd,Za]
   constructor
   ·intro hS
    by_cases hle1:S.card≤1
    ·exact Or.inl (Or.inl (Or.inl ⟨hS,hle1⟩))
    ·by_cases hap:IsAP S
     ·exact Or.inl (Or.inl (Or.inr ⟨hS,by omega,hap⟩))
     ·by_cases hlt:S.card< s
      ·exact Or.inl (Or.inr ⟨hS,by omega,hap,hlt⟩)
      ·exact Or.inr ⟨hS,by omega,hap,by omega⟩
   ·rintro (((⟨hS,_⟩|⟨hS,_⟩)|⟨hS,_⟩)|⟨hS,_⟩) <;> exact hS
  rw[hu,Zq hd1234,Zq hd123,Zq hd12];push_cast;ring
 have hsmall_bd:(F_small.card:ℝ)≤(N:ℝ)+1:=by
  exact_mod_cast Kh N F_small
   (fun S hS=>Zy.mp (hF.1 (Za.mp hS).1))
   (fun S hS=>(Za.mp hS).2)
 have hs_ge5100:5100≤ s:=by
  refine Nat.le_ceil _ |> le_trans ?_ |> Nat.cast_le.mp
  have h1:((5100:ℝ)^(3:ℕ))≤(N:ℝ):=by exact_mod_cast hN5100
  have h2:(5100:ℝ)=((5100:ℝ)^(3:ℕ))^((1:ℝ)/3):=by
   rw[←Real.rpow_natCast,←Real.rpow_mul (by norm_num)];norm_num
  have h3:(5100:ℝ)≤(N:ℝ)^((1:ℝ)/3):=by
   rw[h2];exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have h4:(N:ℝ)^((1:ℝ)/3)≤(N:ℝ)^((2:ℝ)/3) :=Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by norm_num)
  linarith
 have hQlarge_bd:(Q_large.card:ℝ)≤70*(N:ℝ)^((5:ℝ)/3):=by
  have hraw:=Xs N s hs_ge5100 Q_large
   (Qd hF (Zl _ _))
   (fun S hS=>(Za.mp hS).2.2.1)
   (fun S hS=>(Za.mp hS).2.2.2)
  have hs_lb:(N:ℝ)^((2:ℝ)/3)≤(s:ℝ):=Nat.le_ceil _
  have hs_sq:(N:ℝ)^((4:ℝ)/3)≤(s:ℝ)^2:=by
   have h1:=pow_le_pow_left₀ (by positivity) hs_lb 2
   have h2:((N:ℝ)^((2:ℝ)/3))^2=(N:ℝ)^((4:ℝ)/3):=by rw[←Real.rpow_natCast,←Real.rpow_mul hNpos.le];norm_num
   linarith
  have hdiv:70*(N:ℝ)^3/(s:ℝ)^2≤70*(N:ℝ)^3/(N:ℝ)^((4:ℝ)/3) :=div_le_div_of_nonneg_left (by positivity) (by positivity) hs_sq
  have hrpow:70*(N:ℝ)^3/(N:ℝ)^((4:ℝ)/3)=70*(N:ℝ)^((5:ℝ)/3):=by have h3:(N:ℝ)^(3:ℕ)=(N:ℝ)^(3:ℝ):=(Real.rpow_natCast _ _).symm;rw[h3,mul_div_assoc,←Real.rpow_sub hNpos];norm_num
  linarith
 have hN53_nn:(0:ℝ)≤(N:ℝ)^((5:ℝ)/3):=by positivity
 have herr_small:(N:ℝ)+1≤10*(N:ℝ)^((5:ℝ)/3):=by
  rw[one_mul,Real.rpow_one] at h15
  have hNge1:(1:ℝ)≤(N:ℝ):=by exact_mod_cast hN1
  linarith only [h15,hNge1,hN53_nn]
 have herr_log:500*(N:ℝ)*(log (N:ℝ)+2)^2≤10*(N:ℝ)^((5:ℝ)/3):=by
  have hlog_nn:0≤ log (N:ℝ)+2:=by
   have:=Real.log_nonneg (by exact_mod_cast hN1:(1:ℝ)≤(N:ℝ));linarith
  have hsq:(log (N:ℝ)+2)^2≤((N:ℝ)^((1:ℝ)/10))^2 :=pow_le_pow_left₀ hlog_nn hlog 2
  have h15':((N:ℝ)^((1:ℝ)/10))^2=(N:ℝ)^((1:ℝ)/5):=by rw[←Real.rpow_natCast,←Real.rpow_mul hNpos.le];norm_num
  have h65':(N:ℝ)*(N:ℝ)^((1:ℝ)/5)=(N:ℝ)^((6:ℝ)/5):=by
   calc (N:ℝ)*(N:ℝ)^((1:ℝ)/5)=(N:ℝ)^(1:ℝ)*(N:ℝ)^((1:ℝ)/5):=by rw[Real.rpow_one]
     _=(N:ℝ)^((1:ℝ)+1/5):=(Real.rpow_add hNpos _ _).symm
     _=(N:ℝ)^((6:ℝ)/5):=by norm_num
  have hmul:(N:ℝ)*(log (N:ℝ)+2)^2≤(N:ℝ)^((6:ℝ)/5):=by
   calc (N:ℝ)*(log (N:ℝ)+2)^2
       ≤ (N:ℝ)*((N:ℝ)^((1:ℝ)/10))^2:=Zp hsq hNpos.le
     _=(N:ℝ)*(N:ℝ)^((1:ℝ)/5):=by rw[h15']
     _=(N:ℝ)^((6:ℝ)/5):=h65'
  linarith
 have herr_75:8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5)≤10*(N:ℝ)^((5:ℝ)/3):=by linarith
 have h53_le:(N:ℝ)^((5:ℝ)/3)≤(N:ℝ)^2/1000000:=by
  rw [Real.rpow_two] at h532
  linarith only [h532]
 have hN2pos:0<(N:ℝ)^2:=by positivity
 by_cases hstar:∃ c∈Icc 1 N,∀ S∈Q_small,c∈S
 ·obtain⟨c,hc,hc_all⟩:=hstar
  set P_c:=centeredAPRows c F
  set P_nc:=avoidingAPRows c F
  have hPbig_part:(P_big.card:ℝ)=(P_c.card:ℝ)+(P_nc.card:ℝ):=by
   have hd:Disjoint P_c P_nc:=by rw[Zk];intro A h1 h2;exact (Za.mp h2).2 (Za.mp h1).2
   have hu:P_big=P_c∪P_nc:=by
    ext A;simp only[P_big,apRows,P_c,P_nc,centeredAPRows,avoidingAPRows,Zd,Za]
    by_cases hcA:c∈A <;> simp[hcA]
   rw[hu,Zq hd,Nat.cast_add]
  have hdisjQP:Disjoint Q_small P_c:=by rw[Zk];intro S h1 h2;exact (Za.mp h1).2.2.1 (Za.mp (Za.mp h2).1).2.2
  have hdisjQN:Disjoint Q_small P_nc:=by rw[Zk];intro S h1 h2;exact (Za.mp h1).2.2.1 (Za.mp (Za.mp h2).1).2.2
  have hdisjPN:Disjoint P_c P_nc:=by rw[Zk];intro A h1 h2;exact (Za.mp h2).2 (Za.mp h1).2
  have hsub3:Zt N (Q_small∪P_c∪P_nc) :=Qd hF (Zu
    (Zu (Zl _ _)
     ((Zl _ _).trans (Zl _ _)))
    ((Zl _ _).trans (Zl _ _)))
  refine ⟨c,hc,hc_all,hQlarge_bd,hsmall_bd,?_,?_⟩
  ·change (F.card:ℝ)=(F_small.card:ℝ)+(P_c.card:ℝ)+(P_nc.card:ℝ)+(Q_small.card:ℝ)+(Q_large.card:ℝ)
   linarith only [hpart,hPbig_part]
  ·change P_nc.Nonempty → ∃ A∈P_nc,apStep A=1
   intro hnc
   by_contra hno
   have hnostep:∀A∈P_nc,apStep A≠1:=fun A hA hs=>hno ⟨A,hA,hs⟩
   have hst:=VbNoInterval N c hN1000 hc Q_small P_c P_nc hsub3
    hdisjQP hdisjQN hdisjPN
    (fun S hS=>⟨(Za.mp hS).2.2.1,hc_all S hS⟩)
    (fun A hA=>by
     obtain⟨hA',hcA⟩:=Za.mp hA;exact⟨(Za.mp hA').2.2,(Za.mp hA').2.1,hcA⟩)
    (fun A hA=>by
     obtain⟨hA',hncA⟩:=Za.mp hA;exact⟨(Za.mp hA').2.2,(Za.mp hA').2.1,hncA⟩)
    hnc hnostep
   linarith only [hnear,hpart,hPbig_part,hsmall_bd,hQlarge_bd,hst,herr_small,herr_log,herr_75,h53_le,hN2pos,hN53_nn]
 ·exfalso
  push Not at hstar
  have hQsmall_bd:=hempty Q_small (Qd hF (Zl _ _))
   (fun S hS=>⟨(Za.mp hS).2.2.1,(Za.mp hS).2.2.2⟩) hstar
  have hPbig_bd:=X9 N hN1 P_big (Qd hF (Zl _ _))
   (fun A hA=>⟨(Za.mp hA).2.2,(Za.mp hA).2.1⟩)
  have hlog_ge:(1:ℝ)≤ log (N:ℝ)+2:=by
   have:=Real.log_nonneg (by exact_mod_cast hN1:(1:ℝ)≤(N:ℝ));linarith
  have hLsq':log (N:ℝ)+2≤(log (N:ℝ)+2)^2:=by nlinarith only [hlog_ge]
  have h12log:12*(N:ℝ)*(log (N:ℝ)+2)≤10*(N:ℝ)^((5:ℝ)/3):=by
   have:12*(N:ℝ)*(log (N:ℝ)+2)≤500*(N:ℝ)*(log (N:ℝ)+2)^2:=by nlinarith only [hNpos,hLsq']
   linarith only [this,herr_log]
  linarith only [hnear,hpart,hsmall_bd,hPbig_bd,hQsmall_bd,hQlarge_bd,herr_small,h12log,h53_le,hN2pos,hN53_nn]

#print axioms VwStrict
#print axioms XcStrict
#print axioms VbNoInterval
#print axioms licensed_near_max_structure

end Erdos272Licensed
