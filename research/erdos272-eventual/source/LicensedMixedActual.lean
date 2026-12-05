/- Actual interval transfer, modified from the Apache-2.0 proof credited to
@gdyan2022 in lefttosolve2/open-math-agents,
proofs/Erdos272.erdos_272.variants.szabo.lean (exact original SHA256
8035b4e8e8c9713c6f793037018b3e39b9783483cb53ff2be21c933cfc2b49a6).
Keep upstream LICENSE and immutable commit attribution on distribution.
The source's seven real combinatorial bounds are transferred unchanged at
arbitrary scalar threshold, so the stronger scalar lemma applies to the
actual family. New eventual result follows with uniform error absorption.
-/
module
public import LicensedMixedScalar

@[expose] public section
namespace Erdos272Licensed
open Finset Filter Asymptotics Szabo272
open Real (log)
private abbrev Zt:=Erdos272.IsArithInterSet
private abbrev Zf:=Finset
private theorem Za {α:Type*} {s:Finset α} {p:α->Prop} [DecidablePred p] {a:α}:a∈s.filter p↔a∈s/\p a:=Finset.mem_filter
private theorem Zb {α:Type*} [Preorder α] [LocallyFiniteOrder α] {a b x:α}:x∈Finset.Icc a b↔a≤ x/\x≤ b:=Finset.mem_Icc
private theorem Zc {α:Type*} {a:α} {s:Finset α}:a∈(s:Set α)↔a∈s:=Finset.mem_coe
private theorem Zd {α:Type*} [DecidableEq α] {a:α} {s t:Finset α}:a∈s∪t↔a∈s\/a∈t:=Finset.mem_union
private theorem Ze {α:Type*} [DecidableEq α] {a:α} {s:Finset α} (t:Finset α):a∈s->a∈s∪t:=Finset.mem_union_left t
private theorem Zg {α:Type*} [DecidableEq α] {a:α} (s:Finset α) {t:Finset α}:a∈t->a∈s∪t:=Finset.mem_union_right s
private theorem Zh {α β:Type*} {s:Finset α} {t:Finset β} {p:α × β}:p∈s ×ˢ t↔p.1∈s/\p.2∈t:=Finset.mem_product
private theorem Zi {α β:Type*} [DecidableEq β] {f:α->β} {s:Finset α} {b:β}:b∈s.image f↔∃ a∈s,f a=b:=Finset.mem_image
private theorem Zj {α:Type*} {a b:α}:a∈({b}:Finset α)↔a=b:=Finset.mem_singleton
private theorem Zk {α:Type*} {s t:Finset α}:Disjoint s t↔∀ ⦃a⦄,a∈s->a∉t:=Finset.disjoint_left
private theorem Zl {α:Type*} (p:α->Prop) [DecidablePred p] (s:Finset α):s.filter p⊆s:=Finset.filter_subset p s
private theorem Zm {α:Type*} {s t:Finset α} (h:s⊆t):s.card≤ t.card:=Finset.card_le_card h
private theorem Zn {α:Type*} [DecidableEq α] {a:α} {s t:Finset α}:a∈s∩t↔a∈s/\a∈t:=Finset.mem_inter
private theorem Zo {a b c:ℝ} (h:a≤ b) (hc:0≤ c):a*c≤ b*c:=mul_le_mul_of_nonneg_right h hc
private theorem Zp {a b c:ℝ} (h:b≤ c) (ha:0≤ a):a*b≤ a*c:=mul_le_mul_of_nonneg_left h ha
private theorem Zq {α:Type*} [DecidableEq α] {s t:Finset α} (h:Disjoint s t):(s∪t).card=s.card+t.card:=Finset.card_union_of_disjoint h
private theorem Zr {α:Type*} [DecidableEq α] {s₁ s₂:Finset α}:s₁⊆s₁∪s₂:=Finset.subset_union_left
private theorem Zs {α:Type*} [DecidableEq α] {s₁ s₂:Finset α}:s₂⊆s₁∪s₂:=Finset.subset_union_right
private theorem Zu {α:Type*} [DecidableEq α] {s₁ s₂ s₃:Finset α}:s₁⊆s₃->s₂⊆s₃->s₁∪s₂⊆s₃:=Finset.union_subset
private theorem Zw {α:Type*} [DecidableEq α] {a b:α} {s:Finset α}:a∈s.erase b↔a≠b/\a∈s:=Finset.mem_erase
private theorem Zx {α:Type*} [DecidableEq α] {a b:α} {s:Finset α}:a∈insert b s↔a=b\/a∈s:=Finset.mem_insert
private theorem Zy {α:Type*} {s t:Finset α}:s∈t.powerset↔s⊆t:=Finset.mem_powerset
private theorem Zz {α:Type*} {s t:Finset α} {n:ℕ}:s∈t.powersetCard n↔s⊆t/\s.card=n:=Finset.mem_powersetCard
private theorem Yb {α:Type*} [DecidableEq α] {s t:Finset α} (h:s⊆t):(t \ s).card+s.card=t.card:=Finset.card_sdiff_add_card_eq_card h
private theorem Yc {a b:ℕ} (k:ℕ) (h:a≤ b):a*k≤ b*k:=Nat.mul_le_mul_right k h
private theorem Yd (k:ℕ) {a b:ℕ} (h:a≤ b):k*a≤ k*b:=Nat.mul_le_mul_left k h
private theorem Ye {α:Type*} [DecidableEq α] {a:α} {s t:Finset α}:a∈s \ t↔a∈s/\a∉t:=Finset.mem_sdiff
private theorem Yf {α:Type*} [DecidableEq α] {s₁ s₂:Finset α}:s₁∩s₂⊆s₁:=Finset.inter_subset_left
private theorem Yg {α:Type*} [DecidableEq α] {s₁ s₂:Finset α}:s₁∩s₂⊆s₂:=Finset.inter_subset_right
private theorem Yh {α:Type*} [DecidableEq α] (s t:Finset α):(s∪t).card≤ s.card+t.card:=Finset.card_union_le s t
private theorem Yi {α:Type*} [LinearOrder α] {a b:α} (h:a≤ b):max a b=b:=max_eq_right h
private theorem Yj {α:Type*} [LinearOrder α] {a b:α} (h:b≤ a):min a b=b:=min_eq_right h
private theorem Yk {α:Type*} [LinearOrder α] {a b:α} (h:b≤ a):max a b=a:=max_eq_left h
private theorem Yl {α:Type*} [LinearOrder α] {a b:α} (h:a≤ b):min a b=a:=min_eq_left h
private theorem Ym {α:Type*} [LinearOrder α] (a b:α):a≤ max a b:=le_max_left a b
private theorem Yn {α:Type*} [LinearOrder α] (a b:α):b≤ max a b:=le_max_right a b
private theorem Yp {α:Type*} [LinearOrder α] (a b:α):min a b≤ a:=min_le_left a b
private theorem Yq {α:Type*} [LinearOrder α] (a b:α):min a b≤ b:=min_le_right a b
lemma XbBound (N c m_nat:ℕ) (hN:1000≤ N) (hc:c∈Icc 1 N)
  (hm_lo:N/12+2≤ m_nat)
  (Q_c P_c P_nc:Zf (Zf ℕ)) (A_min:Zf ℕ)
  (hF:Zt N (Q_c∪P_c∪P_nc))
  (hdisjQP:Disjoint Q_c P_c) (_hdisjQN:Disjoint Q_c P_nc) (hdisjPN:Disjoint P_c P_nc)
  (hQc:∀ S∈Q_c,¬ IsAP S/\c∈S)
  (hPc:∀ A∈P_c,IsAP A/\2≤ A.card/\c∈A)
  (hPnc:∀ A∈P_nc,IsAP A/\2≤ A.card/\c∉A/\m_nat≤ A.card)
  (hAmin:A_min∈P_nc) (hAmin_card:A_min.card=m_nat)
  (hP1_ne:(P_nc.filter (fun A=>apStep A=1)).Nonempty)
  (hP1_L:∀ A∈P_nc.filter (fun A=>apStep A=1),A⊆Icc 1 (c-1))
  (bound:ℝ)
  (hscalar:∀ (mod2:Bool){x:ℝ},
    (1/12:ℝ)≤(m_nat:ℝ)/(N:ℝ)→
    (m_nat:ℝ)/(N:ℝ)≤x→
    0≤((N-c:ℕ):ℝ)/(N:ℝ)→
    x+((N-c:ℕ):ℝ)/(N:ℝ)≤1→
    CaseBBoundAt bound mod2 ((m_nat:ℝ)/(N:ℝ)) x (((N-c:ℕ):ℝ)/(N:ℝ))) :
  (Q_c.card:ℝ)+(P_c.card:ℝ)+(P_nc.card:ℝ) ≤bound*(N:ℝ)^2+500*(N:ℝ)*(log (N:ℝ)+2)^2 +8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5):=by
 classical
 have hN1:1≤ N:=by omega
 have hNpos:(0:ℝ)<(N:ℝ):=by exact_mod_cast (by omega:0< N)
 have hcN:=(Zb.mp hc).2
 have hlog0:0≤ log (N:ℝ):=Real.log_nonneg (by exact_mod_cast hN1)
 have hlog2_ge:(2:ℝ)≤ log (N:ℝ)+2:=by linarith
 have hLsq:log (N:ℝ)+2≤(log (N:ℝ)+2)^2:=by nlinarith only [hlog2_ge]
 have h1sq:(1:ℝ)≤(log (N:ℝ)+2)^2:=by nlinarith only [hlog2_ge]
 have hsubPnc:∀ A∈P_nc,A⊆Icc 1 N:=fun A hA =>
  Zy.mp (hF.1 (Zg _ hA))
 have hsubPc:∀ A∈P_c,A⊆Icc 1 N:=fun A hA =>
  Zy.mp (hF.1 (Ze _ (Zg _ hA)))
 have hstep11:∀ A∈P_nc,1≤ apStep A/\apStep A≤11:=fun A hA =>
  ⟨(Qg (hsubPnc A hA) (hPnc A hA).1 (hPnc A hA).2.1).1,Xp (hsubPnc A hA) (hPnc A hA).1 (hPnc A hA).2.1 (hPnc A hA).2.2.2 (by omega)⟩
 set P1_nc:=P_nc.filter (fun A=>apStep A=1)
 set P2_nc:=P_nc.filter (fun A=>apStep A=2)
 set P3_nc:=P_nc.filter (fun A=>3≤ apStep A)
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
    have h1:=(Qg (hsubPc A hA) (hPc A hA).1 (hPc A hA).2.1).1
    rcases Nat.eq_or_lt_of_le h1 with h|h
    ·exact Or.inl ⟨hA,h.symm⟩
    ·exact Or.inr ⟨hA,h⟩
   ·rintro (⟨hA,_⟩|⟨hA,_⟩) <;> exact hA
  rw[hu,Zq hd,Nat.cast_add]
 have hPnc_part:(P_nc.card:ℝ)=(P1_nc.card:ℝ)+(P2_nc.card:ℝ)+(P3_nc.card:ℝ):=by
  have hd12:Disjoint P1_nc P2_nc:=by
   rw[Zk];intro A h1 h2
   have:=(Za.mp h1).2;have:=(Za.mp h2).2;omega
  have hd123:Disjoint (P1_nc∪P2_nc) P3_nc:=by
   rw[Zk];intro A h1 h2;have h3:=(Za.mp h2).2
   rcases Zd.mp h1 with h|h <;> (have:=(Za.mp h).2;omega)
  have hu:P_nc=(P1_nc∪P2_nc)∪P3_nc:=by
   ext A;simp only[P1_nc,P2_nc,P3_nc,Zd,Za]
   constructor
   ·intro hA
    have h1:=(hstep11 A hA).1
    by_cases ha1:apStep A=1
    ·exact Or.inl (Or.inl ⟨hA,ha1⟩)
    ·by_cases ha2:apStep A=2
     ·exact Or.inl (Or.inr ⟨hA,ha2⟩)
     ·exact Or.inr ⟨hA,by omega⟩
   ·rintro ((⟨hA,_⟩|⟨hA,_⟩)|⟨hA,_⟩) <;> exact hA
  rw[hu,Zq hd123,Zq hd12,Nat.cast_add,Nat.cast_add]
 have hImg_ne:(P1_nc.image card).Nonempty:=hP1_ne.image _;set m₁:=(P1_nc.image card).min' hImg_ne;obtain⟨A₁,hA₁_mem,hA₁_card⟩:=Zi.mp (min'_mem _ hImg_ne);change A₁.card=m₁ at hA₁_card
 have hm₁_le:∀ A∈P1_nc,m₁≤ A.card:=fun A hA =>
  min'_le _ _ (Zi.mpr ⟨A,hA,rfl⟩)
 have hA₁_Pnc:A₁∈P_nc:=(Za.mp hA₁_mem).1;have hA₁_st:apStep A₁=1:=(Za.mp hA₁_mem).2;have hA₁_L:A₁⊆Icc 1 (c-1):=hP1_L A₁ hA₁_mem;obtain⟨-,-,L₁,k₁,hk₁2,hk₁_eq,hA₁_X⟩ :=Qg (hsubPnc A₁ hA₁_Pnc) (hPnc A₁ hA₁_Pnc).1 (hPnc A₁ hA₁_Pnc).2.1;rw[hA₁_st] at hA₁_X;set R₁:=L₁+(k₁-1)
 have hA₁_Icc:A₁=Icc L₁ R₁:=by
  ext x;rw[hA₁_X,Zb];simp only[mul_one]
  constructor
  ·rintro⟨i,hi,rfl⟩;exact⟨by omega,by dsimp only[R₁];omega⟩
  ·rintro⟨h1,h2⟩;exact⟨x-L₁,by dsimp only[R₁] at h2;omega,by omega⟩
 have hL₁_1:1≤ L₁:=(Zb.mp (hA₁_L (hA₁_Icc ▸ Zb.mpr ⟨le_rfl,by dsimp only[R₁];omega⟩))).1
 have hLR₁:L₁≤ R₁:=by dsimp only[R₁];omega
 have hR₁_c:R₁< c:=by
  have:=(Zb.mp (hA₁_L (hA₁_Icc ▸ Zb.mpr ⟨hLR₁,le_rfl⟩))).2
  have hc1:=(Zb.mp hc).1
  have:1≤ R₁:=by omega
  omega
 have hm₁_eq:R₁-L₁+1=m₁:=by dsimp only[R₁];omega
 set m:ℝ:=(m_nat:ℝ)/(N:ℝ);set m1:ℝ:=(m₁:ℝ)/(N:ℝ);set y:ℝ:=((N-c:ℕ):ℝ)/(N:ℝ)
 have h1my:1-y=(c:ℝ)/(N:ℝ):=by dsimp only[y];rw[Nat.cast_sub hcN];field_simp;ring
 have hm_ge:(1/12:ℝ)≤ m:=by
  dsimp only[m];rw[div_le_div_iff₀ (by norm_num) hNpos,one_mul]
  exact_mod_cast (by omega:N≤ m_nat*12)
 have hmm1:m≤ m1:=by
  dsimp only[m,m1]
  have hm_m1:m_nat≤ m₁:=by rw[←hA₁_card];exact (hPnc A₁ hA₁_Pnc).2.2.2
  exact div_le_div_of_nonneg_right (by exact_mod_cast hm_m1) hNpos.le
 have hy_nn:0≤ y:=by positivity
 have hsum_le:m1+y≤1:=by
  have h1:m₁+(N-c)≤ N:=by
   have:m₁≤ c-1:=by
    have:=Zm hA₁_L;rw[Nat.card_Icc,hA₁_card] at this;omega
   omega
  have h1R:(m₁:ℝ)+((N-c:ℕ):ℝ)≤(N:ℝ):=by exact_mod_cast h1
  dsimp only[m1,y];rw[←add_div,div_le_one hNpos];exact h1R
 set mod2:Bool:=decide (∃ B∈P_nc,apStep B=2/\∀ x∈B,x % 2≠c % 2)
 set S_pc:ℝ:=if mod2 then 1235/1000 else 1645/1000
 set L2:ℝ:=if mod2 then 1/2 else max (1-y) y/2
 have hPc_odd:mod2=true->∀ A∈P_c,Odd (apStep A):=by
  intro hmod A hA;obtain⟨B₂,hB₂,-,hB₂m⟩:=of_decide_eq_true hmod
  have hmeet:=Qe hF
   (Ze _ (Zg _ hA)) (Zg _ hB₂)
   (fun h=>(hPnc B₂ hB₂).2.2.1 (h ▸ (hPc A hA).2.2))
  exact Xx (hsubPc A hA) (hPc A hA).1 (hPc A hA).2.1 (hPc A hA).2.2 hmeet hB₂m
 have hP1nc_bd:(P1_nc.card:ℝ)≤ fInt (1-y) m1*(N:ℝ)^2+8*(N:ℝ):=by
  have h1:fInt ((1-y)/((1:ℕ):ℝ)) m1=fInt (1-y) m1:=by simp
  rw[←h1]
  refine Qy N 1 (c-1) 1 m₁ hN1 le_rfl (by linarith only [hy_nn])
   (fun _=>by
    rw[h1my,div_mul_cancel₀ _ hNpos.ne']
    exact_mod_cast (by omega:c-1-1≤ c))
   P1_nc hP1_L
   (fun A hA=>by
    obtain⟨hAP,hst⟩:=Za.mp hA;obtain⟨-,-,x₀,k,hk2,hcard,hX⟩:=Qg (hsubPnc A hAP) (hPnc A hAP).1 (hPnc A hAP).2.1;rw[hst] at hX
    exact⟨x₀,k,hk2,by rw[←hcard];exact hm₁_le A hA,hX⟩)
   (fun A hA B hB hAB=>Qe hF
    (Zg _ (Za.mp hA).1)
    (Zg _ (Za.mp hB).1) hAB)
 have hP2nc_bd:(P2_nc.card:ℝ)≤ fInt L2 m*(N:ℝ)^2+8*(N:ℝ):=by
  refine V3 N c m_nat hN1 hc mod2 P2_nc
   (Qd hF ((Zl _ _).trans Zs))
   (fun A hA=>by
    obtain⟨hAP,hst⟩:=Za.mp hA;exact⟨(hPnc A hAP).1,(hPnc A hAP).2.1,(hPnc A hAP).2.2.1,(hPnc A hAP).2.2.2,hst⟩)
   (fun hfalse A hA x hx=>by
    obtain⟨hAP,hst⟩:=Za.mp hA;by_contra hne
    have hall:∀ z∈A,z % 2≠c % 2:=fun z hz=>by
     have:=Xi (hsubPnc A hAP) (hPnc A hAP).1 (hPnc A hAP).2.1 z hz x hx
     rw[hst] at this;omega
    have htrue:mod2=true:=decide_eq_true ⟨A,hAP,hst,hall⟩;rw[hfalse] at htrue;exact Bool.false_ne_true htrue)
 have hP3nc_bd:(P3_nc.card:ℝ)≤ pnc3Sum m*(N:ℝ)^2+72*(N:ℝ):=by
  have hraw:=Wg N 3 11 m_nat hN1 (by omega) P3_nc
   (Qd hF ((Zl _ _).trans Zs))
   (fun A hA=>by
    obtain⟨hAP,h3⟩:=Za.mp hA;exact⟨(hPnc A hAP).1,(hPnc A hAP).2.1,(hPnc A hAP).2.2.2,Zb.mpr ⟨h3,(hstep11 A hAP).2⟩⟩)
  have h9:((11+1-3:ℕ):ℝ)=9:=by norm_num
  rw[h9] at hraw;dsimp only[pnc3Sum,m] at hraw ⊢;linarith only [hraw]
 have hPnc_bd:(P_nc.card:ℝ)≤(fInt (1-y) m1+fInt L2 m+pnc3Sum m)*(N:ℝ)^2+88*(N:ℝ):=by linarith only [hPnc_part,hP1nc_bd,hP2nc_bd,hP3nc_bd]
 have hQ_sub:Zt N Q_c :=Qd hF (Zr.trans Zr)
 have hAmin_erase:A_min⊆(Icc 1 N).erase c:=fun x hx =>
  Zw.mpr ⟨fun h=>(hPnc A_min hAmin).2.2.1 (h ▸ hx),hsubPnc A_min hAmin hx⟩
 have hQc_hit_min:∀ S∈Q_c,(S∩A_min).Nonempty:=fun S hS =>
  Qe hF (Ze _ (Ze _ hS)) (Zg _ hAmin)
   (fun h=>(hPnc A_min hAmin).2.2.1 (h ▸ (hQc S hS).2))
 have hQc_m_bd:(Q_c.card:ℝ)≤(m-m^2/2)*(N:ℝ)^2 +8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5):=by
  have h:=Q6 N c hN1 hc Q_c A_min hQ_sub (fun S hS=>(hQc S hS).1)
   (fun S hS=>(hQc S hS).2) hAmin_erase hQc_hit_min
  rw[hAmin_card] at h
  have heq:(m_nat:ℝ)*(N:ℝ)-(m_nat:ℝ)^2/2=(m-m^2/2)*(N:ℝ)^2:=by dsimp only[m];field_simp
  linarith only [h,heq]
 have hPc_hit_A1:∀ A∈P_c,(A∩Icc L₁ R₁).Nonempty:=fun A hA=>by
  rw[←hA₁_Icc]
  exact Qe hF (Ze _ (Zg _ hA))
   (Zg _ hA₁_Pnc) (fun h=>(hPnc A₁ hA₁_Pnc).2.2.1 (h ▸ (hPc A hA).2.2))
 have hPc_left:∀ A∈P_c,∃ z∈A,z≤ R₁:=fun A hA=>by
  obtain⟨z,hz⟩:=hPc_hit_A1 A hA;exact⟨z,(Zn.mp hz).1,(Zb.mp (Zn.mp hz).2).2⟩
 have hPc_left_all:=Xh N c R₁ hN1 hc hR₁_c P_c hsubPc hPc hPc_left
 have hR1_prod:(R₁:ℝ)*((N-c:ℕ):ℝ)≤ y*(1-y)*(N:ℝ)^2:=by
  have h1:(R₁:ℝ)≤(c:ℝ):=by exact_mod_cast (by omega:R₁≤ c)
  have h2:y*(1-y)*(N:ℝ)^2=(c:ℝ)*((N-c:ℕ):ℝ):=by dsimp only[y];rw[Nat.cast_sub hcN];field_simp;ring
  have h3:(R₁:ℝ)*((N-c:ℕ):ℝ)≤(c:ℝ)*((N-c:ℕ):ℝ) :=Zo h1 (by positivity)
  linarith only [h2,h3]
 have hP1c_y:(P1_c.card:ℝ)≤ y*(1-y)*(N:ℝ)^2+2*(N:ℝ):=by linarith only [hPc_left_all.1,hR1_prod]
 have hP2c_y:(P2_c.card:ℝ)≤(S_pc-1)*y*(1-y)*(N:ℝ)^2 +4*(N:ℝ)*(log (N:ℝ)+2):=by
  cases hmod:mod2
  ·have hS:S_pc-1=645/1000:=by dsimp only[S_pc];rw[hmod];norm_num
   rw[hS];linarith only [hPc_left_all.2.1,hR1_prod]
  ·have hS:S_pc-1=235/1000:=by dsimp only[S_pc];rw[hmod];norm_num
   rw[hS];linarith only [hPc_left_all.2.2 (hPc_odd hmod),hR1_prod]
 have hP2N_bd:(P2_c.card:ℝ)+(P2_nc.card:ℝ)+(P3_nc.card:ℝ) ≤(129/800:ℝ)*(N:ℝ)^2+12*(N:ℝ)*(log (N:ℝ)+2):=by
  set Pge2:=P2_c∪(P2_nc∪P3_nc)
  have hd23:Disjoint P2_nc P3_nc:=by
   rw[Zk];intro A h1 h2
   have:=(Za.mp h1).2;have:=(Za.mp h2).2;omega
  have hd_c_nc:Disjoint P2_c (P2_nc∪P3_nc) :=Finset.disjoint_of_subset_left (Zl _ _)
    (Finset.disjoint_of_subset_right (Zu (Zl _ _) (Zl _ _)) hdisjPN)
  have hsub2:Zt N Pge2 :=Qd hF (Zu
    (((Zl _ _).trans Zs).trans Zr)
    (Zu ((Zl _ _).trans Zs)
     ((Zl _ _).trans Zs)))
  have hbd:=Wz N hN1 Pge2 hsub2 (fun A hA=>by
   rcases Zd.mp hA with h1|h23
   ·obtain⟨hA',h2⟩:=Za.mp h1;exact⟨(hPc A hA').1,(hPc A hA').2.1,h2⟩
   ·rcases Zd.mp h23 with h2|h3
    ·obtain⟨hA',hst⟩:=Za.mp h2;exact⟨(hPnc A hA').1,(hPnc A hA').2.1,by omega⟩
    ·obtain⟨hA',hst⟩:=Za.mp h3;exact⟨(hPnc A hA').1,(hPnc A hA').2.1,by omega⟩)
  dsimp only[Pge2] at hbd;rw[Zq hd_c_nc,Zq hd23,Nat.cast_add,Nat.cast_add] at hbd;linarith only [hbd]
 have hQP1_amgm:(Q_c.card:ℝ)+(P1_c.card:ℝ) ≤((1+2*m-m^2)/4)*(N:ℝ)^2+2*(N:ℝ) +8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5):=by
  have hP1Q_sub:Zt N (P1_c∪Q_c) :=Qd hF (Zu
    (((Zl _ _).trans Zs).trans Zr)
    (Zr.trans Zr))
  have hP1Q_disj:Disjoint P1_c Q_c :=Finset.disjoint_of_subset_left (Zl _ _) hdisjQP.symm
  have ham:=Xn N c hN1 hc P1_c Q_c A_min hP1Q_sub hP1Q_disj
   (fun A hA=>by
    obtain⟨hA',h1⟩:=Za.mp hA;exact⟨(hPc A hA').1,(hPc A hA').2.1,(hPc A hA').2.2,h1⟩)
   hQc hAmin_erase
  have hnh:=Qw N c hN1 Q_c A_min hQ_sub (fun S hS=>(hQc S hS).1)
   (fun S hS=>(hQc S hS).2) hAmin_erase hQc_hit_min
  have hQs:(Q_c.card:ℝ)=((Qa c A_min Q_c).card:ℝ) +((Q_c \ Qa c A_min Q_c).card:ℝ):=by
   have:=Yb (Qx c A_min Q_c)
   exact_mod_cast (by omega:Q_c.card=(Qa c A_min Q_c).card+(Q_c \ Qa c A_min Q_c).card)
  rw[hAmin_card] at ham
  have heq:(m_nat:ℝ)*(N:ℝ)-(m_nat:ℝ)^2/2+((N:ℝ)-(m_nat:ℝ))^2/4 =((1+2*m-m^2)/4)*(N:ℝ)^2:=by dsimp only[m];field_simp;ring
  linarith only [ham,hnh,hQs,heq]
 have hok:CaseBBoundAt bound mod2 m m1 y:=hscalar mod2 hm_ge hmm1 hy_nn hsum_le
 rcases hok with ⟨hmodT,hb1⟩|hb2|hb3|hb4|hb5|hb6|hb7
 ·
  obtain⟨B₂,hB₂,-,hB₂m⟩:=of_decide_eq_true hmodT
  have hPQ_sub:Zt N (P_c∪Q_c) :=Qd hF (Zu
    (Zs.trans Zr)
    (Zr.trans Zr))
  have hB₂_erase:B₂⊆(Icc 1 N).erase c:=fun x hx =>
   Zw.mpr ⟨fun h=>(hPnc B₂ hB₂).2.2.1 (h ▸ hx),hsubPnc B₂ hB₂ hx⟩
  have hq2:=Wv N c 2 hN1 hc le_rfl P_c Q_c B₂ hPQ_sub hdisjQP.symm hPc hQc
   hB₂_erase hB₂m
   (fun A hA=>Qe hF (Ze _ (Zg _ hA))
    (Zg _ hB₂) (fun h=>(hPnc B₂ hB₂).2.2.1 (h ▸ (hPc A hA).2.2)))
   (fun S hS=>Qe hF (Ze _ (Ze _ hS))
    (Zg _ hB₂) (fun h=>(hPnc B₂ hB₂).2.2.1 (h ▸ (hQc S hS).2)))
  have h38:(1/2-1/(2*((2:ℕ):ℝ)^2):ℝ)=3/8:=by norm_num
  rw[h38] at hq2
  have hmain:(3/8+(fInt (1-y) m1+fInt L2 m+pnc3Sum m))*(N:ℝ)^2≤bound*(N:ℝ)^2:=by
   exact Zo hb1 (sq_nonneg _)
  have herr:210*(N:ℝ)*(log (N:ℝ)+2)^2+88*(N:ℝ) ≤500*(N:ℝ)*(log (N:ℝ)+2)^2:=by nlinarith only [hNpos,h1sq]
  linarith only [hq2,hPnc_bd,hmain,herr]
 ·
  have hPQ_sub:Zt N (P_c∪Q_c) :=Qd hF (Zu
    (Zs.trans Zr)
    (Zr.trans Zr))
  have hq:=Vl N c L₁ R₁ hN1 hc hL₁_1 hLR₁ hR₁_c mod2 P_c Q_c
   hPQ_sub hdisjQP.symm hPc hPc_hit_A1 hPc_odd hQc
  dsimp only at hq;rw[hm₁_eq] at hq;change ((Qa c (Icc L₁ R₁) Q_c).card:ℝ)+(P_c.card:ℝ) ≤((m1-m1^2/2) +max ((43/100*y)^2/(114/100)) (y-y^2-(57/100)*m1+(57/200)*m1^2)*S_pc) *(N:ℝ)^2 +250*(N:ℝ)*(log (N:ℝ)+2)^2 at hq
  have hA1_erase:Icc L₁ R₁⊆(Icc 1 N).erase c:=by
   rw[←hA₁_Icc]
   exact fun x hx=>Zw.mpr ⟨fun h=>(hPnc A₁ hA₁_Pnc).2.2.1 (h ▸ hx),hsubPnc A₁ hA₁_Pnc hx⟩
  have hQc_hit_A1:∀ S∈Q_c,(S∩Icc L₁ R₁).Nonempty:=fun S hS=>by
   rw[←hA₁_Icc]
   exact Qe hF (Ze _ (Ze _ hS))
    (Zg _ hA₁_Pnc) (fun h=>(hPnc A₁ hA₁_Pnc).2.2.1 (h ▸ (hQc S hS).2))
  have hnh:=Qw N c hN1 Q_c (Icc L₁ R₁) hQ_sub (fun S hS=>(hQc S hS).1)
   (fun S hS=>(hQc S hS).2) hA1_erase hQc_hit_A1
  have hQs:(Q_c.card:ℝ)=((Qa c (Icc L₁ R₁) Q_c).card:ℝ) +((Q_c \ Qa c (Icc L₁ R₁) Q_c).card:ℝ):=by
   have:=Yb (Qx c (Icc L₁ R₁) Q_c)
   exact_mod_cast (by omega:Q_c.card=(Qa c (Icc L₁ R₁) Q_c).card +(Q_c \ Qa c (Icc L₁ R₁) Q_c).card)
  have hmain:((m1-m1^2/2) +max ((43/100*y)^2/(114/100)) (y-y^2-(57/100)*m1+(57/200)*m1^2)*S_pc +(fInt (1-y) m1+fInt L2 m+pnc3Sum m))*(N:ℝ)^2≤bound*(N:ℝ)^2:=by
   exact Zo hb2 (sq_nonneg _)
  have herr:250*(N:ℝ)*(log (N:ℝ)+2)^2+88*(N:ℝ) ≤500*(N:ℝ)*(log (N:ℝ)+2)^2:=by nlinarith only [hNpos,h1sq]
  linarith only [hq,hnh,hQs,hPnc_bd,hmain,herr]
 ·
  have hP1Q_sub:Zt N (P1_c∪Q_c) :=Qd hF (Zu
    (((Zl _ _).trans Zs).trans Zr)
    (Zr.trans Zr))
  have hP1Q_disj:Disjoint P1_c Q_c :=Finset.disjoint_of_subset_left (Zl _ _) hdisjQP.symm
  have hA1_seq1:∀ x,x∈A₁↔∃ i< m₁,x=L₁+i*1:=by rw[←hA₁_card,hk₁_eq];exact hA₁_X
  have hR1_eq:L₁+(m₁-1)*1< c:=by rw[mul_one,←hA₁_card,hk₁_eq];exact hR₁_c
  have hst1:=Xd N c L₁ 1 m₁ hN1 hc le_rfl (by omega) hL₁_1 hR1_eq A₁ hA1_seq1
   P1_c Q_c hP1Q_sub hP1Q_disj
   (fun A hA=>by
    obtain⟨hA',h1⟩:=Za.mp hA;exact⟨(hPc A hA').1,(hPc A hA').2.1,(hPc A hA').2.2,h1⟩)
   (fun A hA=>by rw[hA₁_Icc];exact hPc_hit_A1 A (Za.mp hA).1) hQc
  dsimp only at hst1;simp only[mul_one,Nat.cast_one,sub_self,zero_mul,zero_sub] at hst1
  have hg0:(0:ℝ)≤((c-(L₁+(m₁-1)):ℕ):ℝ)/(N:ℝ):=by positivity
  have hmax_le:max (m1-m1^2/2+max 0 (-(((c-(L₁+(m₁-1)):ℕ):ℝ)/(N:ℝ)))^2/(4-2))
    (y-y^2-((c-(L₁+(m₁-1)):ℕ):ℝ)/(N:ℝ)*y) ≤
    max (m1-m1^2/2) (y-y^2):=by
   have h0:max (0:ℝ) (-(((c-(L₁+(m₁-1)):ℕ):ℝ)/(N:ℝ)))=0 :=Yk (by linarith only [hg0])
   rw[h0,zero_pow two_ne_zero,zero_div,add_zero];exact max_le (Ym _ _) (le_trans (sub_le_self _ (mul_nonneg hg0 hy_nn)) (Yn _ _))
  have hA1_erase:A₁⊆(Icc 1 N).erase c:=fun x hx =>
   Zw.mpr ⟨fun h=>(hPnc A₁ hA₁_Pnc).2.2.1 (h ▸ hx),hsubPnc A₁ hA₁_Pnc hx⟩
  have hQc_hit_A1':∀ S∈Q_c,(S∩A₁).Nonempty:=fun S hS =>
   Qe hF (Ze _ (Ze _ hS))
    (Zg _ hA₁_Pnc) (fun h=>(hPnc A₁ hA₁_Pnc).2.2.1 (h ▸ (hQc S hS).2))
  have hnh:=Qw N c hN1 Q_c A₁ hQ_sub (fun S hS=>(hQc S hS).1)
   (fun S hS=>(hQc S hS).2) hA1_erase hQc_hit_A1'
  have hQs:(Q_c.card:ℝ)=((Qa c A₁ Q_c).card:ℝ) +((Q_c \ Qa c A₁ Q_c).card:ℝ):=by
   have:=Yb (Qx c A₁ Q_c)
   exact_mod_cast (by omega:Q_c.card=(Qa c A₁ Q_c).card+(Q_c \ Qa c A₁ Q_c).card)
  have hst1':(Q_c.card:ℝ)+(P1_c.card:ℝ) ≤ max (m1-m1^2/2) (y-y^2)*(N:ℝ)^2+12*(N:ℝ) +8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5):=by
   have hmul:max (m1-m1^2/2+max 0 (-(((c-(L₁+(m₁-1)):ℕ):ℝ)/(N:ℝ)))^2/(4-2))
     (y-y^2-((c-(L₁+(m₁-1)):ℕ):ℝ)/(N:ℝ)*y)*(N:ℝ)^2 ≤
     max (m1-m1^2/2) (y-y^2)*(N:ℝ)^2 :=
    Zo hmax_le (sq_nonneg _)
   change ((Qa c A₁ Q_c).card:ℝ)+(P1_c.card:ℝ) ≤ max (m1-m1^2/2+max 0 (-(((c-(L₁+(m₁-1)):ℕ):ℝ)/(N:ℝ)))^2/(4-2))
     (y-y^2-((c-(L₁+(m₁-1)):ℕ):ℝ)/(N:ℝ)*y)*(N:ℝ)^2+12*(N:ℝ) at hst1
   linarith only [hst1,hmul,hnh,hQs]
  have hmain:(max (m1-m1^2/2) (y-y^2)+fInt (1-y) m1+129/800)*(N:ℝ)^2 ≤bound*(N:ℝ)^2:=by
   exact Zo hb3 (sq_nonneg _)
  have herr:12*(N:ℝ)+8*(N:ℝ)+12*(N:ℝ)*(log (N:ℝ)+2) ≤500*(N:ℝ)*(log (N:ℝ)+2)^2:=by nlinarith only [hNpos,hLsq,h1sq]
  linarith only [hPc_part,hPnc_part,hst1',hP1nc_bd,hP2N_bd,hmain,herr]
 ·
  have hPc_y:(P_c.card:ℝ)≤ S_pc*y*(1-y)*(N:ℝ)^2 +2*(N:ℝ)+4*(N:ℝ)*(log (N:ℝ)+2):=by
   have heq:y*(1-y)*(N:ℝ)^2+(S_pc-1)*y*(1-y)*(N:ℝ)^2 =S_pc*y*(1-y)*(N:ℝ)^2:=by ring
   linarith only [hPc_part,hP1c_y,hP2c_y,heq]
  have hmain:((m-m^2/2)+S_pc*y*(1-y) +(fInt (1-y) m1+fInt L2 m+pnc3Sum m))*(N:ℝ)^2≤bound*(N:ℝ)^2:=by
   exact Zo hb4 (sq_nonneg _)
  have herr:2*(N:ℝ)+4*(N:ℝ)*(log (N:ℝ)+2)+88*(N:ℝ) ≤500*(N:ℝ)*(log (N:ℝ)+2)^2:=by nlinarith only [hNpos,hLsq,h1sq]
  linarith only [hQc_m_bd,hPc_y,hPnc_bd,hmain,herr]
 ·
  have hmain:((1+2*m-m^2)/4+(S_pc-1)*y*(1-y) +(fInt (1-y) m1+fInt L2 m+pnc3Sum m))*(N:ℝ)^2≤bound*(N:ℝ)^2:=by
   exact Zo hb5 (sq_nonneg _)
  have herr:2*(N:ℝ)+4*(N:ℝ)*(log (N:ℝ)+2)+88*(N:ℝ) ≤500*(N:ℝ)*(log (N:ℝ)+2)^2:=by nlinarith only [hNpos,hLsq,h1sq]
  linarith only [hPc_part,hQP1_amgm,hP2c_y,hPnc_bd,hmain,herr]
 ·
  have hQP1_split:(Q_c.card:ℝ)+(P1_c.card:ℝ) ≤((m-m^2/2)+y*(1-y))*(N:ℝ)^2+2*(N:ℝ) +8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5):=by
   have heq:(m-m^2/2)*(N:ℝ)^2+y*(1-y)*(N:ℝ)^2 =((m-m^2/2)+y*(1-y))*(N:ℝ)^2:=by ring
   linarith only [hQc_m_bd,hP1c_y,heq]
  have hQP1_min:(Q_c.card:ℝ)+(P1_c.card:ℝ) ≤ min ((1+2*m-m^2)/4) ((m-m^2/2)+y*(1-y))*(N:ℝ)^2 +2*(N:ℝ)+8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5):=by
   rcases le_total ((1+2*m-m^2)/4) ((m-m^2/2)+y*(1-y)) with hle|hge
   ·rw[Yl hle];exact hQP1_amgm
   ·rw[Yj hge];exact hQP1_split
  have hmain:(min ((1+2*m-m^2)/4) ((m-m^2/2)+y*(1-y)) +fInt (1-y) m1+129/800)*(N:ℝ)^2≤bound*(N:ℝ)^2:=by
   exact Zo hb6 (sq_nonneg _)
  have herr:2*(N:ℝ)+8*(N:ℝ)+12*(N:ℝ)*(log (N:ℝ)+2) ≤500*(N:ℝ)*(log (N:ℝ)+2)^2:=by nlinarith only [hNpos,hLsq,h1sq]
  linarith only [hPc_part,hPnc_part,hQP1_min,hP1nc_bd,hP2N_bd,hmain,herr]
 ·
  have hP1_union_sub:Zt N (P1_c∪P1_nc) :=Qd hF (Zu
    (((Zl _ _).trans Zs).trans Zr)
    ((Zl _ _).trans Zs))
  have hhelly:=V7 N c m₁ hN1 hc (by omega) P1_c P1_nc hP1_union_sub
   (fun A hA=>by
    obtain⟨hA',h1⟩:=Za.mp hA;exact⟨(hPc A hA').1,(hPc A hA').2.1,(hPc A hA').2.2,h1⟩)
   (fun A hA=>by
    obtain⟨hA',h1⟩:=Za.mp hA;exact⟨(hPnc A hA').1,(hPnc A hA').2.1,hP1_L A hA,hm₁_le A hA,h1⟩)
   hP1_ne
  dsimp only at hhelly;have hbeta:(c:ℝ)/(N:ℝ)=1-y:=h1my.symm
  have h1mb:1-(c:ℝ)/(N:ℝ)=y:=by rw[hbeta];ring
  rw[h1mb,hbeta] at hhelly
  have hmain:((m-m^2/2) +max (max (if 2*m1≤1-y then 1/4-m1^2/2 else 0)
         (if 1/2≤ m1 then (1-m1)^2/2 else 1/6))
      (max (y*(1-y)+(max 0 (1-2*y-m1))^2/2)
         (m1*y+(max 0 (1-y-m1))^2/2))+129/800)*(N:ℝ)^2 ≤
    bound*(N:ℝ)^2:=by
   exact Zo hb7 (sq_nonneg _)
  have herr:10*(N:ℝ)+12*(N:ℝ)*(log (N:ℝ)+2) ≤500*(N:ℝ)*(log (N:ℝ)+2)^2:=by nlinarith only [hNpos,hLsq,h1sq]
  linarith only [hPc_part,hPnc_part,hQc_m_bd,hhelly,hP2N_bd,hmain,herr]
/-- Exact strict bound whenever even one AP avoider is short; this
does not assume the absence of interval avoiders. -/
lemma smallAvoiderGap (N c m_nat:ℕ)(hN:1000≤N)(hc:c∈Icc 1 N)
  (Q_c P_c P_nc:Finset (Finset ℕ))(A_min:Finset ℕ)
  (hF:Zt N (Q_c∪P_c∪P_nc))
  (hdisjPN:Disjoint P_c P_nc)
  (hQc:∀ S∈Q_c,¬IsAP S /\ c∈S)
  (hPc:∀ A∈P_c,IsAP A /\ 2≤A.card /\ c∈A)
  (hPnc:∀ A∈P_nc,IsAP A /\ 2≤A.card /\ c∉A)
  (hAmin:A_min∈P_nc)(hAmin_card:A_min.card=m_nat)
  (hm_small:m_nat≤N/12+1):
   (Q_c.card:ℝ)+(P_c.card:ℝ)+(P_nc.card:ℝ)≤
    (499/1000:ℝ)*(N:ℝ)^2+500*(N:ℝ)*(log (N:ℝ)+2)^2+
      8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5):=by
 classical
 have hN1:1≤N:=by omega
 have hNpos:0<(N:ℝ):=by exact_mod_cast (by omega:0<N)
 have hlog0:0≤log (N:ℝ):=Real.log_nonneg (by exact_mod_cast hN1)
 have hlog2_ge:(2:ℝ)≤log (N:ℝ)+2:=by linarith
 have hLsq:log (N:ℝ)+2≤(log (N:ℝ)+2)^2:=by nlinarith only [hlog2_ge]
 have hsubN:∀ A∈P_nc,A⊆Icc 1 N:=fun A hA=>Zy.mp (hF.1 (Zg _ hA))
 have hQ_sub:Zt N Q_c :=Qd hF (Zr.trans Zr)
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
/-- Uniform oriented mixed-interval boundary theorem. It applies to any
asymptotically near-maximal concentrated literal family, with a 100 N^(5/3)
contamination budget. Reflecting the actual family gives the opposite
orientation. No assumption about the size of the shortest avoider.
-/
theorem licensed_left_interval_shape (ε:ℝ)(hε:0<ε):
  ∀ᶠ N:ℕ in Filter.atTop,
    ∀ (c m_nat:ℕ)(Q_c P_c P_nc:Finset (Finset ℕ))(A_min:Finset ℕ),
    c∈Icc 1 N →
    Erdos272.IsArithInterSet N (Q_c∪P_c∪P_nc) →
    Disjoint Q_c P_c → Disjoint Q_c P_nc → Disjoint P_c P_nc →
    (∀ S∈Q_c,¬IsAP S /\ c∈S) →
    (∀ A∈P_c,IsAP A /\ 2≤A.card /\ c∈A) →
    (∀ A∈P_nc,IsAP A /\ 2≤A.card /\ c∉A /\ m_nat≤A.card) →
    A_min∈P_nc → A_min.card=m_nat →
    (P_nc.filter (fun A=>apStep A=1)).Nonempty →
    (∀ A∈P_nc.filter (fun A=>apStep A=1),A⊆Icc 1 (c-1)) →
    (N:ℝ)^2/2-100*(N:ℝ)^((5:ℝ)/3)≤
       (Q_c.card:ℝ)+(P_c.card:ℝ)+(P_nc.card:ℝ) →
    1/2-ε<(m_nat:ℝ)/(N:ℝ) ∧ ((N-c:ℕ):ℝ)/(N:ℝ)<ε:=by
 classical
 obtain ⟨δ,hδ,hδtiny,hscalar⟩:=mixed_bound_away ε hε
 have h1:=Filter.eventually_ge_atTop (1000:ℕ)
 have h4:=Wr (ε:=(1:ℝ)/10) (by norm_num)
 have h5:=Qi (a:=(6:ℝ)/5) (b:=(5:ℝ)/3) (C:=50) (by norm_num)
 have h6:=Qi (a:=(7:ℝ)/5) (b:=(5:ℝ)/3) (C:=8*(512:ℝ)^6/10) (by norm_num)
 have h8:=Qi (a:=(5:ℝ)/3) (b:=(2:ℝ)) (C:=240/δ) (by norm_num)
 filter_upwards [h1,h4,h5,h6,h8] with N hN1000 hlog h65 h75 hscale
 have hN1:1≤N:=by omega
 have hNpos:(0:ℝ)<(N:ℝ):=by exact_mod_cast (by omega:0<N)
 have herr_log:500*(N:ℝ)*(log (N:ℝ)+2)^2≤10*(N:ℝ)^((5:ℝ)/3):=by
  have hlog_nn:0≤log (N:ℝ)+2:=by
    have:=Real.log_nonneg (by exact_mod_cast hN1:(1:ℝ)≤(N:ℝ));linarith
  have hsq:(log (N:ℝ)+2)^2≤((N:ℝ)^((1:ℝ)/10))^2:=pow_le_pow_left₀ hlog_nn hlog 2
  have h15':((N:ℝ)^((1:ℝ)/10))^2=(N:ℝ)^((1:ℝ)/5):=by
    rw[←Real.rpow_natCast,←Real.rpow_mul hNpos.le];norm_num
  have h65':(N:ℝ)*(N:ℝ)^((1:ℝ)/5)=(N:ℝ)^((6:ℝ)/5):=by
    calc (N:ℝ)*(N:ℝ)^((1:ℝ)/5)=(N:ℝ)^(1:ℝ)*(N:ℝ)^((1:ℝ)/5):=by rw[Real.rpow_one]
      _=(N:ℝ)^((1:ℝ)+1/5):=(Real.rpow_add hNpos _ _).symm
      _=(N:ℝ)^((6:ℝ)/5):=by norm_num
  have hmul:(N:ℝ)*(log (N:ℝ)+2)^2≤(N:ℝ)^((6:ℝ)/5):=by
    calc (N:ℝ)*(log (N:ℝ)+2)^2
      ≤ (N:ℝ)*((N:ℝ)^((1:ℝ)/10))^2:=Zp hsq hNpos.le
      _=(N:ℝ)*(N:ℝ)^((1:ℝ)/5):=by rw[h15']
      _=(N:ℝ)^((6:ℝ)/5):=h65'
  linarith only [hmul,h65]
 have herr_75:8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5)≤10*(N:ℝ)^((5:ℝ)/3):=by
    linarith only [h75]
 have hscaled:120*(N:ℝ)^((5:ℝ)/3)≤δ*(N:ℝ)^2/2:=by
    rw [Real.rpow_two] at hscale
    have hm:=mul_le_mul_of_nonneg_right hscale hδ.le
    have he:(240/δ*(N:ℝ)^((5:ℝ)/3))*δ=240*(N:ℝ)^((5:ℝ)/3):=by
      field_simp [hδ.ne'] <;> ring
    rw [he] at hm
    nlinarith only [hm]
 have hδN:0<δ*(N:ℝ)^2:=by positivity
 intro c m_nat Q_c P_c P_nc A_min hc hF hdQP hdQN hdPN hQc hPc hPnc
    hAmin hAmin_card hP1_ne hP1_L hnear
 by_contra hno
 have haw:(m_nat:ℝ)/(N:ℝ)≤1/2-ε ∨ ε≤((N-c:ℕ):ℝ)/(N:ℝ):=by
    by_cases hm:(m_nat:ℝ)/(N:ℝ)≤1/2-ε
    ·exact Or.inl hm
    ·right
     by_contra hy
     exact hno ⟨lt_of_not_ge hm,lt_of_not_ge hy⟩
 have hbd:(Q_c.card:ℝ)+(P_c.card:ℝ)+(P_nc.card:ℝ)≤
    (1/2-δ)*(N:ℝ)^2+500*(N:ℝ)*(log (N:ℝ)+2)^2+
      8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5):=by
    by_cases hm_small:m_nat≤N/12+1
    ·have hsmall:=smallAvoiderGap N c m_nat hN1000 hc Q_c P_c P_nc A_min hF hdPN
       hQc hPc (fun A hA=>⟨(hPnc A hA).1,(hPnc A hA).2.1,(hPnc A hA).2.2.1⟩)
       hAmin hAmin_card hm_small
     have hmul: (499/1000:ℝ)*(N:ℝ)^2≤(1/2-δ)*(N:ℝ)^2:=
       mul_le_mul_of_nonneg_right (by linarith only [hδtiny]) (sq_nonneg _)
     linarith only [hsmall,hmul]
    ·exact XbBound N c m_nat hN1000 hc (by omega) Q_c P_c P_nc A_min
       hF hdQP hdQN hdPN hQc hPc hPnc hAmin hAmin_card hP1_ne hP1_L
       (1/2-δ) (fun mod2 {x} hm hmx hy hs=>hscalar mod2 (x:=x) hm hmx hy hs haw)
 linarith only [hnear,hbd,herr_log,herr_75,hscaled,hδN]

#print axioms XbBound
#print axioms smallAvoiderGap
#print axioms licensed_left_interval_shape
end Erdos272Licensed
