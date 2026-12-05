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
public import Szabo272LicensedPart26

@[expose] public section
namespace Szabo272
open Finset Filter Asymptotics
open Real (log)
def CaseBBoundOK (mod2:Bool) (m m1 y:ℝ):Prop :=
 let S_pc:ℝ:=if mod2 then 1235/1000 else 1645/1000
 let L2:ℝ:=if mod2 then 1/2 else max (1-y) y/2
 let pnc1:=fInt (1-y) m1
 let pnc2:=fInt L2 m
 let pnc3:=pnc3Sum m
 let pnc:=pnc1+pnc2+pnc3
 let c1:ℝ:=if 2*m1≤1-y then 1/4-m1^2/2 else 0
 let c2:ℝ:=if 1/2≤ m1 then (1-m1)^2/2 else 1/6
 let c3:ℝ:=y*(1-y)+(max 0 (1-2*y-m1))^2/2
 let c4:ℝ:=m1*y+(max 0 (1-y-m1))^2/2
 (mod2=true/\3/8+pnc≤1/2) ∨
 ((m1-m1^2/2) +max ((43/100*y)^2/(114/100)) (y-y^2-(57/100)*m1+(57/200)*m1^2)*S_pc +pnc≤1/2) ∨
 (max (m1-m1^2/2) (y-y^2)+pnc1+129/800≤1/2) ∨
 ((m-m^2/2)+S_pc*y*(1-y)+pnc≤1/2) ∨
 ((1+2*m-m^2)/4+(S_pc-1)*y*(1-y)+pnc≤1/2) ∨
 (min ((1+2*m-m^2)/4) ((m-m^2/2)+y*(1-y))+pnc1+129/800≤1/2) ∨
 ((m-m^2/2)+max (max c1 c2) (max c3 c4)+129/800≤1/2)
lemma Vi {m1 y d S:ℝ} (hm1:45/100≤ m1) (hy:0≤ y) (hsum:m1+y≤1)
  (hd0:0≤ d) (hd5:d≤5/100) (hS1:1235/1000≤ S) (hS2:S≤1645/1000) :
  (m1-m1^2/2)+(y-y^2-(57/100)*m1+(57/200)*m1^2)*S +fInt (1-y) m1+d^2/2≤1/2:=by
 have hm1_val:(34875/100000:ℝ)≤ m1-m1^2/2:=by nlinarith
 have hlin:(57/100)*m1-(57/200)*m1^2=(57/100)*(m1-m1^2/2):=by ring
 unfold fInt
 split_ifs with hlt h2m
 ·linarith
 ·have hy10:y≤1/10:=by linarith
  have hneg:y-y^2-(57/100)*m1+(57/200)*m1^2≤-(98/1000):=by nlinarith
  have hSneg:(y-y^2-(57/100)*m1+(57/200)*m1^2)*S≤-(98/1000)*(1235/1000):=by nlinarith
  nlinarith[sq_nonneg (m1-1/2)]
 ·have hcore:(m1-m1^2/2)+(1-y-m1)^2/2=1/2-y*(1-m1-y/2):=by ring
  have hy2:y^2/2≤ y*(1-m1-y/2):=by nlinarith
  have hq:y-y^2-(57/100)*m1+(57/200)*m1^2≤ y-y^2-1987875/10000000:=by nlinarith
  have hquad_pos:(S+1/2)*y^2-S*y+(1987875/10000000)*S-d^2/2≥0:=by
   have h4:4*(S+1/2)*((S+1/2)*y^2-S*y+(1987875/10000000)*S-d^2/2) =(2*(S+1/2)*y-S)^2+(4*(S+1/2)*((1987875/10000000)*S-d^2/2)-S^2):=by ring
   have hdisc:0≤4*(S+1/2)*((1987875/10000000)*S-d^2/2)-S^2:=by nlinarith[sq_nonneg (S-14/10),sq_nonneg d]
   nlinarith[sq_nonneg (2*(S+1/2)*y-S)]
  nlinarith
lemma Km (mod2:Bool) {m m1 y:ℝ}
  (hm:1/2≤ m) (hmm1:m≤ m1) (hy:0≤ y) (hsum:m1+y≤1) :
  CaseBBoundOK mod2 m m1 y:=by
 right;left
 set S:ℝ:=if mod2 then 1235/1000 else 1645/1000
 have hS1:1235/1000≤ S:=by dsimp only[S];split_ifs <;> norm_num
 have hS2:S≤1645/1000:=by dsimp only[S];split_ifs <;> norm_num
 have hp2:fInt (if mod2 then 1/2 else max (1-y) y/2) m=0:=by
  refine W9 (by linarith) ?_
  split_ifs
  ·exact hm
  ·have:max (1-y) y≤1:=max_le (by linarith) (by linarith)
   linarith
 have hp3:pnc3Sum m=0:=Ww (by linarith)
 rw[hp2,hp3,add_zero,add_zero]
 have h1:(m1-m1^2/2)+((43/100*y)^2/(114/100))*S+fInt (1-y) m1≤1/2:=by
  have hp1:fInt (1-y) m1=(1-y-m1)^2/2:=by
   unfold fInt
   split_ifs with h1 h2
   ·linarith
   ·have:y=0/\m1=1/2:=by constructor <;> linarith
    rw[this.1,this.2];norm_num
   ·rfl
  rw[hp1]
  have hS_nn:0≤(43/100*y)^2/(114/100):=by positivity
  have hS_ub:((43/100*y)^2/(114/100))*S≤((43/100*y)^2/(114/100))*(1645/1000) :=Zp hS2 hS_nn;nlinarith
 have h2:=Vi (d:=0) (by linarith) hy hsum le_rfl (by norm_num) hS1 hS2
 have hmax:max ((43/100*y)^2/(114/100)) (y-y^2-(57/100)*m1+(57/200)*m1^2)*S ≤1/2-(m1-m1^2/2)-fInt (1-y) m1:=by
  rw[max_mul_of_nonneg _ _ (by linarith:0≤ S)]
  exact max_le (by linarith) (by linarith)
 linarith
lemma V6 {m m1 y:ℝ}
  (hm1:45/100≤ m) (hm2:m≤1/2) (hmm1:m≤ m1) (hy:0≤ y) (hsum:m1+y≤1) :
  let d:ℝ:=1/2-m
  ((m1-m1^2/2)+((43/100*y)^2/(114/100))*(1645/1000)+fInt (1-y) m1+d^2/2≤1/2) ∨
  ((m-m^2/2)+(1645/1000)*y*(1-y)+fInt (1-y) m1+d^2/2≤1/2):=by
 intro d
 have hd0:0≤ d:=by dsimp only[d];linarith
 have hd5:d≤5/100:=by dsimp only[d];linarith
 by_cases hC1:m1≤1/2-(3/4)*d
 ·left
  unfold fInt;split_ifs with hlt h2m
  ·linarith only[hlt,hsum]
  ·have hy10:y≤1/10:=by linarith only[hm1,hmm1,h2m]
   nlinarith only[hd0,hd5,hy,hy10,hm1,hmm1,hC1,h2m,sq_nonneg (1/2-m1-(3/4)*d)]
  ·have hy_ge:(3/2)*d≤ y:=by linarith only[hC1,h2m]
   nlinarith only[hd0,hd5,hy,hy_ge,hm1,hmm1,hC1,hsum,sq_nonneg (y-(3/2)*d)]
 push Not at hC1
 by_cases hC2:y≤(1/10)*d
 ·right
  have hp1_le:fInt (1-y) m1≤ fInt (1-y) (1/2-(3/4)*d) :=Wb (by linarith only[hd5]) hC1.le (by linarith only[hm1,hmm1,hsum])
  have hp1_eq:fInt (1-y) (1/2-(3/4)*d)≤(1/2-y+(3/4)*d)^2/2:=by
   unfold fInt;split_ifs with hlt h2m
   ·positivity
   ·nlinarith only[hd0,hd5,hy,hC2,h2m]
   ·nlinarith only[hd0,hd5,hy,hC2]
  have hm_eq:m=1/2-d:=by dsimp only[d];ring
  rw[hm_eq];nlinarith only[hd0,hd5,hy,hC2,hp1_le,hp1_eq]
 push Not at hC2
 by_cases hC4b:(3/2)*d≤ y
 ·left
  unfold fInt;split_ifs with hlt h2m
  ·linarith only[hlt,hsum]
  ·linarith only[hC1,hC4b,h2m]
  ·nlinarith only[hd0,hd5,hy,hC4b,hC1,hsum,sq_nonneg (y-(3/2)*d)]
 push Not at hC4b
 by_cases hC3:72/100≤ m1
 ·right
  have hp1_le:fInt (1-y) m1≤(1-y-m1)^2/2:=by
   unfold fInt;split_ifs with hlt h2m
   ·positivity
   ·linarith only[hC3,hy,h2m]
   ·exact le_rfl
  have hsq:(1-y-m1)^2≤(28/100-y)^2:=by nlinarith only[hC3,hsum]
  have hm_eq:m=1/2-d:=by dsimp only[d];ring
  rw[hm_eq];nlinarith only[hd0,hd5,hy,hC4b,hp1_le,hsq]
 ·push Not at hC3
  left
  have hbox_y:(y-(1/10)*d)*((3/2)*d-y)≥0:=mul_nonneg (by linarith only[hC2]) (by linarith only[hC4b])
  unfold fInt;split_ifs with hlt h2m
  ·linarith only[hlt,hsum]
  ·have hd2:d^2≤(5/100)*(10*y):=by nlinarith only[hd0,hd5,hC2]
   nlinarith only[sq_nonneg (m1-1/2),hd0,hd5,hy,hC4b,hd2]
  ·nlinarith only[hd0,hd5,hy,hC2,hC4b,hC3,hbox_y]
lemma Kl (mod2:Bool) {m m1 y:ℝ}
  (hm1:45/100≤ m) (hm2:m≤1/2) (hmm1:m≤ m1) (hy:0≤ y) (hsum:m1+y≤1) :
  CaseBBoundOK mod2 m m1 y:=by
 set S:ℝ:=if mod2 then 1235/1000 else 1645/1000
 have hS1:1235/1000≤ S:=by dsimp only[S];split_ifs <;> norm_num
 have hS2:S≤1645/1000:=by dsimp only[S];split_ifs <;> norm_num
 set d:ℝ:=1/2-m
 have hd0:0≤ d:=by dsimp only[d];linarith
 have hd5:d≤5/100:=by dsimp only[d];linarith
 have hp3:pnc3Sum m=0:=Ww (by linarith)
 have hp2:fInt (if mod2 then 1/2 else max (1-y) y/2) m≤ d^2/2:=by
  have hL2:(if mod2 then (1/2:ℝ) else max (1-y) y/2)≤1/2:=by
   split_ifs
   ·exact le_rfl
   ·have:max (1-y) y≤1:=max_le (by linarith) (by linarith)
    linarith
  have hL2_nn:0≤(if mod2 then (1/2:ℝ) else max (1-y) y/2):=by
   split_ifs
   ·norm_num
   ·exact div_nonneg (le_trans hy (Yn _ _)) (by norm_num)
  have h1:=Wf hL2_nn hL2 (by linarith:0≤ m)
  have h2:fInt (1/2) m=d^2/2:=by
   unfold fInt
   split_ifs with hlt h2m
   ·linarith
   ·linarith
   ·dsimp only[d]
  linarith
 have hq2b:=Vi (d:=d) (by linarith) hy hsum hd0 hd5 hS1 hS2
 rcases V6 hm1 hm2 hmm1 hy hsum with hqa|hsm
 ·right;left
  change (m1-m1^2/2)+((43/100*y)^2/(114/100))*(1645/1000)+fInt (1-y) m1+d^2/2≤1/2 at hqa;rw[hp3,add_zero]
  have hS_ub:((43/100*y)^2/(114/100))*S≤((43/100*y)^2/(114/100))*(1645/1000) :=Zp hS2 (by positivity)
  have hmax:max ((43/100*y)^2/(114/100)) (y-y^2-(57/100)*m1+(57/200)*m1^2)*S ≤1/2-(m1-m1^2/2)-fInt (1-y) m1-d^2/2:=by
   rw[max_mul_of_nonneg _ _ (by linarith:0≤ S)]
   exact max_le (by linarith only[hqa,hS_ub]) (by linarith only[hq2b])
  change (m1-m1^2/2) +max ((43/100*y)^2/(114/100)) (y-y^2-(57/100)*m1+(57/200)*m1^2)*S +(fInt (1-y) m1+fInt (if mod2=true then 1/2 else max (1-y) y/2) m)≤1/2
  linarith only[hmax,hp2]
 ·right;right;right;left
  change (m-m^2/2)+(1645/1000)*y*(1-y)+fInt (1-y) m1+d^2/2≤1/2 at hsm;rw[hp3,add_zero]
  have hy1y:0≤ y*(1-y):=mul_nonneg hy (by linarith)
  have hS_ub:S*y*(1-y)≤(1645/1000)*y*(1-y):=by nlinarith
  change (m-m^2/2)+S*y*(1-y) +(fInt (1-y) m1+fInt (if mod2=true then 1/2 else max (1-y) y/2) m)≤1/2
  linarith only[hsm,hS_ub,hp2]

end Szabo272
