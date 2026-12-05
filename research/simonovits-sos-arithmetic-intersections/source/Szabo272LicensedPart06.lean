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
public import Szabo272LicensedPart05

@[expose] public section
namespace Szabo272
open Finset Filter Asymptotics
open Real (log)
lemma Xt (N a L b M:ℕ) (hN:1≤ N) (haL:a+L≤ N) (hbM:b+M≤ N) :(57/100:ℝ)*(L:ℝ)*(M:ℝ)-50*(N:ℝ)*(log (N:ℝ)+2) ≤((((Icc (a+1) (a+L)) ×ˢ (Icc (b+1) (b+M))).filter
    (fun p=>Nat.gcd p.1 p.2=1)).card:ℝ):=by
 let S:=(Icc (a+1) (a+L)) ×ˢ (Icc (b+1) (b+M))
 have hpart:(S.filter (fun p=>Nat.gcd p.1 p.2=1)).card +(S.filter (fun p=>1< Nat.gcd p.1 p.2)).card=S.card:=by
  have heq:S.filter (fun p=>1< Nat.gcd p.1 p.2) =S.filter (fun p=>¬ (Nat.gcd p.1 p.2=1)):=by
   refine filter_congr fun p hp=>?_
   have hp1:0< p.1:=by have:=(Zb.mp (Zh.mp hp).1).1;omega
   have hg:0< Nat.gcd p.1 p.2:=Nat.gcd_pos_of_pos_left p.2 hp1;omega
  rw[heq];exact card_filter_add_card_filter_not _
 have hScard:(S.card:ℝ)=(L:ℝ)*(M:ℝ):=by
  rw[card_product,Nat.card_Icc,Nat.card_Icc]
  have h1:a+L+1-(a+1)=L:=by omega
  have h2:b+M+1-(b+1)=M:=by omega
  rw[h1,h2,Nat.cast_mul]
 have hpartR:((S.filter (fun p=>Nat.gcd p.1 p.2=1)).card:ℝ) +((S.filter (fun p=>1< Nat.gcd p.1 p.2)).card:ℝ)=(L:ℝ)*(M:ℝ):=by rw[←hScard];exact_mod_cast hpart
 linarith[Wt N a L b M hN haL hbM]
lemma W5 (N a L:ℕ) (hN:1≤ N) (haL:a+L≤ N) :(285/1000:ℝ)*(L:ℝ)^2-26*(N:ℝ)*(log (N:ℝ)+2) ≤((((Icc (a+1) (a+L)) ×ˢ (Icc (a+1) (a+L))).filter
    (fun p=>p.1< p.2/\Nat.gcd p.1 p.2=1)).card:ℝ):=by
 let I:=Icc (a+1) (a+L)
 let Cop:=(I ×ˢ I).filter (fun p=>Nat.gcd p.1 p.2=1)
 let Tri:=(I ×ˢ I).filter (fun p=>p.1< p.2/\Nat.gcd p.1 p.2=1)
 let Tri':=(I ×ˢ I).filter (fun p=>p.2< p.1/\Nat.gcd p.1 p.2=1)
 let Diag:=(I ×ˢ I).filter (fun p=>p.1=p.2/\Nat.gcd p.1 p.2=1)
 have hcard_eq:Tri'.card=Tri.card:=by
  refine card_bij (fun p _=>(p.2,p.1)) ?_ ?_ ?_
  ·intro p hp
   obtain⟨hpI,hlt,hg⟩:=Za.mp hp;obtain⟨h1,h2⟩:=Zh.mp hpI
   exact Za.mpr ⟨Zh.mpr ⟨h2,h1⟩,hlt,by rw[Nat.gcd_comm];exact hg⟩
  ·intro p _ q _ h;ext <;> [exact congrArg Prod.snd h;exact congrArg Prod.fst h]
  ·intro p hp
   obtain⟨hpI,hlt,hg⟩:=Za.mp hp;obtain⟨h1,h2⟩:=Zh.mp hpI
   exact⟨(p.2,p.1),Za.mpr ⟨Zh.mpr ⟨h2,h1⟩,hlt,by rw[Nat.gcd_comm];exact hg⟩,rfl⟩
 have hdiag:Diag.card≤1:=by
  have hsub:Diag⊆{(1,1)}:=by
   rintro⟨x,y⟩ hp
   obtain⟨-,heq,hg⟩:=Za.mp hp;simp only at heq hg;rw[heq,Nat.gcd_self] at hg;simp[heq.trans hg,hg]
  exact (Zm hsub).trans (by simp)
 have hcover:Cop⊆Tri∪Tri'∪Diag:=by
  intro p hp;obtain⟨hpI,hg⟩:=Za.mp hp
  rcases lt_trichotomy p.1 p.2 with hlt|heq|hgt
  ·exact Ze _ (Ze _ (Za.mpr ⟨hpI,hlt,hg⟩))
  ·exact Zg _ (Za.mpr ⟨hpI,heq,hg⟩)
  ·exact Ze _ (Zg _ (Za.mpr ⟨hpI,hgt,hg⟩))
 have hle:Cop.card≤2*Tri.card+1:=by have h1:=Zm hcover;have h2:=Yh (Tri∪Tri') Diag;have h3:=Yh Tri Tri';omega
 have hleR:(Cop.card:ℝ)≤2*(Tri.card:ℝ)+1:=by exact_mod_cast hle
 have hbox:=Xt N a L a L hN haL haL
 have hN1:(1:ℝ)≤(N:ℝ):=by exact_mod_cast hN
 have hlog_nonneg:0≤ log (N:ℝ):=Real.log_nonneg hN1;nlinarith
noncomputable def fInt (L m:ℝ):ℝ :=if L< m then 0 else if 2*m≤ L then L^2/4-m^2/2 else (L-m)^2/2
lemma Vf (L m:ℝ) (hm:0≤ m):0≤ fInt L m:=by
 unfold fInt
 split_ifs with h1 h2
 ·exact le_rfl
 ·nlinarith
 ·positivity
lemma Wf {L₁ L₂ m:ℝ} (h0:0≤ L₁) (h12:L₁≤ L₂) (hm:0≤ m) :fInt L₁ m≤ fInt L₂ m:=by
 unfold fInt
 split_ifs with h1 h2 h3 h4 h5 h6
 ·exact le_rfl
 ·nlinarith
 ·positivity
 ·linarith
 ·nlinarith
 ·linarith
 ·linarith
 ·nlinarith
 ·nlinarith
lemma Xr (L m:ℝ) (hL:0≤ L) (hm:0≤ m) :fInt L m≤ L^2/4:=by
 unfold fInt
 split_ifs with h1 h2
 ·positivity
 ·nlinarith
 ·nlinarith
lemma Xm (p q m:ℕ) :((((Icc 0 p) ×ˢ (Icc 0 q)).filter (fun z=>m≤ z.1+z.2)).card:ℝ) ≤ fInt ((p+q:ℕ):ℝ) (m:ℝ)+3*((p+q:ℕ):ℝ)+2:=by
 suffices hsym:∀ a b:ℕ,a≤ b →
   ((((Icc 0 a) ×ˢ (Icc 0 b)).filter (fun z=>m≤ z.1+z.2)).card:ℝ) ≤ fInt ((a+b:ℕ):ℝ) (m:ℝ)+3*((a+b:ℕ):ℝ)+2 by
  rcases le_total p q with hpq|hqp
  ·exact hsym p q hpq
  ·have heq:(((Icc 0 p) ×ˢ (Icc 0 q)).filter (fun z=>m≤ z.1+z.2)).card =(((Icc 0 q) ×ˢ (Icc 0 p)).filter (fun z=>m≤ z.1+z.2)).card:=by
    refine card_bij (fun z _=>(z.2,z.1)) ?_ ?_ ?_
    ·intro z hz
     obtain⟨hzP,hzm⟩:=Za.mp hz;obtain⟨h1,h2⟩:=Zh.mp hzP
     exact Za.mpr ⟨Zh.mpr ⟨h2,h1⟩,by omega⟩
    ·intro z _ w _ h;ext <;> [exact congrArg Prod.snd h;exact congrArg Prod.fst h]
    ·intro z hz
     obtain⟨hzP,hzm⟩:=Za.mp hz;obtain⟨h1,h2⟩:=Zh.mp hzP
     exact⟨(z.2,z.1),Za.mpr ⟨Zh.mpr ⟨h2,h1⟩,by omega⟩,rfl⟩
   rw[heq,add_comm p q];exact hsym q p hqp
 intro a b hab;set L:=a+b
 set S:=((Icc 0 a) ×ˢ (Icc 0 b)).filter (fun z=>m≤ z.1+z.2)
 rcases lt_or_ge L m with hLm|hmL
 ·have hSe:S=∅:=by
   rw[eq_empty_iff_forall_notMem];intro z hz;obtain⟨hzP,hzm⟩:=Za.mp hz;have h1:=(Zb.mp (Zh.mp hzP).1).2;have h2:=(Zb.mp (Zh.mp hzP).2).2;omega
  rw[hSe,card_empty,Nat.cast_zero]
  have:=Vf (L:ℝ) (m:ℝ) (Nat.cast_nonneg m)
  positivity
 ·
  have hL_ge:(m:ℝ)≤(L:ℝ):=by exact_mod_cast hmL
  rcases le_or_gt m a with hma|ham
  ·
   set E:=((Icc 0 a) ×ˢ (Icc 0 b)).filter (fun z=>z.1+z.2< m)
   have hpart:S.card+E.card=(a+1)*(b+1):=by
    have heq:E=((Icc 0 a) ×ˢ (Icc 0 b)).filter (fun z=>¬ (m≤ z.1+z.2)):=by
     refine filter_congr fun _ _=>by omega
    rw[heq]
    simpa [S,card_product,Nat.card_Icc] using
     card_filter_add_card_filter_not (s:=(Icc 0 a) ×ˢ (Icc 0 b))
      (p:=fun z=>m≤ z.1+z.2)
   have hE_ge:m*m≤2*E.card:=by
    have hsub:(range m).sigma (fun x=>range (m-x)) ⊆
      E.map ⟨fun z=>⟨z.1,z.2⟩,fun ⟨x₁,y₁⟩ ⟨x₂,y₂⟩ h=>by simp at h;ext <;> simp[h]⟩:=by
     intro ⟨x,y⟩ hxy;obtain⟨hx,hy⟩:=mem_sigma.mp hxy;dsimp only at hx hy;rw[mem_range] at hx hy;rw[Finset.mem_map]
     exact⟨(x,y),Za.mpr ⟨Zh.mpr
      ⟨Zb.mpr ⟨Nat.zero_le _,by omega⟩,Zb.mpr ⟨Nat.zero_le _,by omega⟩⟩,
      by omega⟩,rfl⟩
    have hsig:((range m).sigma (fun x=>range (m-x))).card =∑ x∈range m,(m-x):=by
     rw[card_sigma];refine Finset.sum_congr rfl fun x _=>card_range _
    have hsum_ge:∀ n:ℕ,n*n≤2*∑ x∈range n,(n-x):=by
     intro n
     induction n with
     | zero=>simp
     | succ k ih =>
      have h1:∑ x∈range (k+1),(k+1-x) =(k+1)+∑ x∈range k,(k-x):=by rw[sum_range_succ'];simp only[Nat.sub_zero,Nat.succ_sub_succ_eq_sub];omega
      rw[h1];nlinarith
    have hcardE:∑ x∈range m,(m-x)≤ E.card:=by
     rw[←hsig]
     exact (Zm hsub).trans (by rw[card_map])
    have:=hsum_ge m
    omega
   have hpartR:(S.card:ℝ)+(E.card:ℝ)=((a:ℝ)+1)*((b:ℝ)+1):=by exact_mod_cast hpart
   have hER:(m:ℝ)^2/2≤(E.card:ℝ):=by
    have:(m:ℝ)*(m:ℝ)≤2*(E.card:ℝ):=by exact_mod_cast hE_ge
    nlinarith
   have hf:fInt (L:ℝ) (m:ℝ)=(L:ℝ)^2/4-(m:ℝ)^2/2:=by
    unfold fInt
    rw[if_neg (by linarith),if_pos (by exact_mod_cast (by omega:2*m≤ L))]
   rw[hf]
   have hLab:(L:ℝ)=(a:ℝ)+(b:ℝ):=by exact_mod_cast rfl
   nlinarith[sq_nonneg ((a:ℝ)-(b:ℝ))]
  ·rcases le_or_gt m b with hmb|hbm
   ·
    have hsub:S⊆(Icc 0 a).biUnion (fun x =>
      (Icc (m-x) b).image (fun y=>(x,y))):=by
     intro ⟨x,y⟩ hxy;obtain⟨hP,hzm⟩:=Za.mp hxy;obtain⟨hx,hy⟩:=Zh.mp hP
     refine mem_biUnion.mpr ⟨x,hx,Zi.mpr ⟨y,?_,rfl⟩⟩
     exact Zb.mpr ⟨by omega,(Zb.mp hy).2⟩
    have hScard:S.card≤∑ x∈Icc 0 a,(b+1-(m-x)):=by
     calc S.card≤((Icc 0 a).biUnion (fun x =>
             (Icc (m-x) b).image (fun y=>(x,y)))).card:=Zm hsub
       _≤∑ x∈Icc 0 a,((Icc (m-x) b).image (fun y=>(x,y))).card :=
           card_biUnion_le
       _≤∑ x∈Icc 0 a,(Icc (m-x) b).card :=
           Finset.sum_le_sum fun _ _=>card_image_le
       _=∑ x∈Icc 0 a,(b+1-(m-x)) :=
           Finset.sum_congr rfl fun _ _=>Nat.card_Icc _ _
    have hsum_eq:2*∑ x∈Icc 0 a,(b+1-(m-x)) =(a+1)*(2*b+2-2*m+a):=by
     have hterm:∀ x∈Icc 0 a,b+1-(m-x)=(b+1-m)+x:=by intro x hx;have:=(Zb.mp hx).2;omega
     rw[Finset.sum_congr rfl hterm,Finset.sum_add_distrib,Finset.sum_const,Nat.card_Icc]
     have hsumx:∀ n:ℕ,2*∑ x∈Icc 0 n,x=n*(n+1):=by
      intro n
      induction n with
      | zero=>simp
      | succ k ih =>
       rw[sum_Icc_succ_top (Nat.zero_le _)];nlinarith
     simp only[Nat.sub_zero,smul_eq_mul];have h2x:=hsumx a
     have hmul2:2*(b+1-m)=2*b+2-2*m:=by omega
     calc 2*((a+1)*(b+1-m)+∑ x∈Icc 0 a,x)
         = (a+1)*(2*(b+1-m))+2*∑ x∈Icc 0 a,x:=by ring
       _=(a+1)*(2*b+2-2*m)+a*(a+1):=by rw[hmul2,h2x]
       _=(a+1)*(2*b+2-2*m+a):=by ring
    have hSR:2*(S.card:ℝ)≤((a:ℝ)+1)*(2*(b:ℝ)+2-2*(m:ℝ)+(a:ℝ)):=by
     have h1:2*S.card≤(a+1)*(2*b+2-2*m+a):=by omega
     have h1R:(2*S.card:ℝ)≤((a+1:ℕ):ℝ)*((2*b+2-2*m+a:ℕ):ℝ):=by exact_mod_cast h1
     have hcast:((2*b+2-2*m+a:ℕ):ℝ)=2*(b:ℝ)+2-2*(m:ℝ)+(a:ℝ):=by
      have hle:2*m≤2*b+2:=by omega
      have:2*b+2-2*m+a=(2*b+2+a)-2*m:=by omega
      rw[this,Nat.cast_sub (by omega)]
      push_cast;ring
     rw[hcast] at h1R;push_cast at h1R;linarith
    have hLab:(L:ℝ)=(a:ℝ)+(b:ℝ):=by exact_mod_cast rfl
    have ha_lt_m:(a:ℝ)≤(m:ℝ):=by exact_mod_cast (le_of_lt ham)
    have ha_nn:(0:ℝ)≤(a:ℝ):=Nat.cast_nonneg a;have hm_nn:(0:ℝ)≤(m:ℝ):=Nat.cast_nonneg m;unfold fInt
    rw[if_neg (by linarith)]
    split_ifs with h2m
    ·
     nlinarith[sq_nonneg ((L:ℝ)-2*(m:ℝ)),mul_nonneg (sub_nonneg.mpr ha_lt_m)
      (show 0≤2*(L:ℝ)-3*(m:ℝ)-(a:ℝ) by linarith)]
    ·
     nlinarith[sq_nonneg ((L:ℝ)-(m:ℝ)-(a:ℝ))]
   ·
    set r:=L-m
    have hsub:S⊆(Icc 0 r).biUnion (fun u =>
      (Icc 0 (r-u)).image (fun v=>(a-u,b-v))):=by
     intro ⟨x,y⟩ hxy;obtain⟨hP,hzm⟩:=Za.mp hxy;have hx:=(Zb.mp (Zh.mp hP).1).2;have hy:=(Zb.mp (Zh.mp hP).2).2
     refine mem_biUnion.mpr ⟨a-x,Zb.mpr ⟨Nat.zero_le _,by omega⟩,Zi.mpr ⟨b-y,Zb.mpr ⟨Nat.zero_le _,by omega⟩,?_⟩⟩
     ext <;> dsimp <;> omega
    have hScard:S.card≤∑ u∈Icc 0 r,(r-u+1):=by
     calc S.card≤((Icc 0 r).biUnion (fun u =>
             (Icc 0 (r-u)).image (fun v=>(a-u,b-v)))).card :=
           Zm hsub
       _≤∑ u∈Icc 0 r,((Icc 0 (r-u)).image (fun v=>(a-u,b-v))).card :=
           card_biUnion_le
       _≤∑ u∈Icc 0 r,(Icc 0 (r-u)).card :=
           Finset.sum_le_sum fun _ _=>card_image_le
       _=∑ u∈Icc 0 r,(r-u+1) :=
           Finset.sum_congr rfl fun _ _=>by rw[Nat.card_Icc];omega
    have htri:∀ n:ℕ,2*∑ u∈Icc 0 n,(n-u+1)=(n+1)*(n+2):=by
     intro n
     induction n with
     | zero=>simp
     | succ k ih =>
      have h1:∑ u∈Icc 0 (k+1),(k+1-u+1) =(k+2)+∑ u∈Icc 0 k,(k-u+1):=by
       have hshift:∑ u∈Icc 0 (k+1),(k+1-u+1) =∑ u∈range (k+2),(k+1-u+1):=by congr 1;ext u;simp only[Zb,mem_range];omega
       have hshift2:∑ u∈Icc 0 k,(k-u+1) =∑ u∈range (k+1),(k-u+1):=by congr 1;ext u;simp only[Zb,mem_range];omega
       rw[hshift,hshift2,sum_range_succ'];simp only[Nat.sub_zero,Nat.succ_sub_succ_eq_sub];omega
      rw[h1];nlinarith
    have hSR:2*(S.card:ℝ)≤((r:ℝ)+1)*((r:ℝ)+2):=by
     have:=htri r
     have:2*S.card≤(r+1)*(r+2):=by omega
     exact_mod_cast this
    have hr_eq:(r:ℝ)=(L:ℝ)-(m:ℝ):=by rw[Nat.cast_sub hmL]
    have hf:fInt (L:ℝ) (m:ℝ)=((L:ℝ)-(m:ℝ))^2/2:=by
     unfold fInt
     rw[if_neg (by linarith),if_neg (by
      have:(L:ℝ)<2*(m:ℝ):=by exact_mod_cast (by omega:L<2*m)
      linarith)]
    rw[hf]
    have hr_le:(r:ℝ)≤(L:ℝ):=by exact_mod_cast (Nat.sub_le L m)
    nlinarith

end Szabo272
