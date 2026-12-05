/- Elementary exact quantitative gap in the high-m mixed interval branch.
The two candidate bounds are those in the licensed LTS proof, with strict
margin now paid uniformly by (d²+y²)/1000, d=max(0,1/2−m).
Mathematical adapter. -/
module
public import LicensedMixedCert

@[expose] public section
namespace Erdos272Licensed
open Szabo272

noncomputable def mixedGap (d y:ℝ):ℝ := (d^2+y^2)/1000
noncomputable def mixedA (d x y:ℝ):ℝ :=
  x-x^2/2+(27/100)*y^2+fInt (1-y) x+d^2/2
noncomputable def mixedB (d x y:ℝ):ℝ :=
  3/8-d/2+(1645/1000)*y*(1-y)+fInt (1-y) x

private lemma fInt_le_half_sq (L x:ℝ):fInt L x≤(L-x)^2/2:=by
  unfold fInt
  split_ifs
  ·positivity
  ·nlinarith only [sq_nonneg (L/2-x)]
  ·exact le_rfl

private lemma mixedA_first {d x y:ℝ}(hs:x+y≤1)(h:2*x≤1-y):
    mixedA d x y=1/2-(x-1/2)^2-y/2+(52/100)*y^2+d^2/2:=by
  have hle:¬1-y<x:=by linarith only [hs]
  unfold mixedA fInt
  rw [if_neg hle,if_pos h]
  ring

private lemma mixedA_second {d x y:ℝ}(hs:x+y≤1)(h:¬2*x≤1-y):
    mixedA d x y=1/2-(1-x)*y+(77/100)*y^2+d^2/2:=by
  have hle:¬1-y<x:=by linarith only [hs]
  unfold mixedA fInt
  rw [if_neg hle,if_neg h]
  ring

private lemma mixedA_large_y {d x y:ℝ}(hd:0≤d)(hd5:d≤5/100)
    (hx:1/2-d≤x)(hy:0≤y)(hs:x+y≤1)(hlarge:(3/2)*d≤y):
    mixedA d x y≤1/2-mixedGap d y:=by
  have hdy:d≤(2/3)*y:=by linarith only [hlarge]
  have hdSq:d^2≤(5/100)*d:=by
    nlinarith only [mul_nonneg hd (sub_nonneg.mpr hd5)]
  by_cases hf:2*x≤1-y
  ·have hy10:y≤1/10:=by linarith only [hx,hd5,hf]
   have hySq:y^2≤(1/10)*y:=by
    nlinarith only [mul_nonneg hy (sub_nonneg.mpr hy10)]
   rw [mixedA_first hs hf,mixedGap]
   nlinarith only [sq_nonneg (x-1/2),hdSq,hdy,hySq,hy]
  ·have hsumprod:y^2≤(1-x)*y:=by
    nlinarith only [mul_nonneg hy (show 0≤1-x-y by linarith only [hs])]
   have hd2y:d^2≤((2/3)*y)^2:=pow_le_pow_left₀ hd hdy 2
   rw [mixedA_second hs hf,mixedGap]
   nlinarith only [hsumprod,hd2y,sq_nonneg y]

/-- Exact quadratic margin in the transition range m∈[.45,.5]. -/
lemma mixed_AB_margin {d x y:ℝ}(hd:0≤d)(hd5:d≤5/100)
    (hx:1/2-d≤x)(hy:0≤y)(hs:x+y≤1):
    mixedA d x y≤1/2-mixedGap d y ∨
      mixedB d x y≤1/2-mixedGap d y:=by
  have hx45:45/100≤x:=by linarith only [hx,hd5]
  have hy55:y≤55/100:=by linarith only [hx45,hs]
  have hdSq:d^2≤(5/100)*d:=by
    nlinarith only [mul_nonneg hd (sub_nonneg.mpr hd5)]
  by_cases hC1:x≤1/2-(3/4)*d
  ·left
   by_cases hf:2*x≤1-y
   ·have hy10:y≤1/10:=by linarith only [hx45,hf]
    have hySq:y^2≤(1/10)*y:=by
      nlinarith only [mul_nonneg hy (sub_nonneg.mpr hy10)]
    have hxSq:((3/4)*d)^2≤(1/2-x)^2:=
      pow_le_pow_left₀ (by positivity) (by linarith only [hC1]) 2
    rw [mixedA_first hs hf,mixedGap]
    nlinarith only [hxSq,hySq,hy,sq_nonneg d]
   ·have hlarge:(3/2)*d≤y:=by
      have hgt:=lt_of_not_ge hf
      linarith only [hgt,hC1]
    exact mixedA_large_y hd hd5 hx hy hs hlarge
  ·have hC1ge:1/2-(3/4)*d≤x:=le_of_lt (lt_of_not_ge hC1)
   by_cases hC2:y≤(1/10)*d
   ·right
    have hf:fInt (1-y) x≤(1/2-y+(3/4)*d)^2/2:=by
      calc
        fInt (1-y) x≤fInt (1-y) (1/2-(3/4)*d):=
          Wb (by linarith only [hd5]) hC1ge (by linarith only [hx45,hs])
        _≤(1-y-(1/2-(3/4)*d))^2/2:=fInt_le_half_sq _ _
        _=_:=by ring
    have hmono:(1145/1000-(3/4)*d)*y-(1145/1000)*y^2≤
        (1145/1000-(3/4)*d)*((1/10)*d)-(1145/1000)*((1/10)*d)^2:=by
      have hprod:=mul_nonneg (sub_nonneg.mpr hC2)
        (show 0≤(1145/1000:ℝ)-(3/4)*d-(1145/1000)*((1/10)*d+y) by
          linarith only [hC2,hd5])
      nlinarith only [hprod]
    have hySq:y^2≤((1/10)*d)^2:=pow_le_pow_left₀ hy hC2 2
    unfold mixedB mixedGap
    nlinarith only [hf,hmono,hySq,hdSq,hd]
   ·have hC2ge:(1/10)*d≤y:=le_of_lt (lt_of_not_ge hC2)
    by_cases hlarge:(3/2)*d≤y
    ·exact Or.inl (mixedA_large_y hd hd5 hx hy hs hlarge)
    ·have hy15:y≤(3/2)*d:=le_of_lt (lt_of_not_ge hlarge)
     have hy75:y≤75/1000:=by linarith only [hy15,hd5]
     have hySq:y^2≤((3/2)*d)^2:=pow_le_pow_left₀ hy hy15 2
     by_cases hx72:72/100≤x
     ·right
      have hs0:0≤1-y-x:=by linarith only [hs]
      have hs_le:1-y-x≤28/100-y:=by linarith only [hx72]
      have hfsq:(1-y-x)^2≤(28/100-y)^2:=pow_le_pow_left₀ hs0 hs_le 2
      have hf: fInt (1-y) x≤(28/100-y)^2/2:=
        (fInt_le_half_sq _ _).trans (by linarith only [hfsq])
      have hdSq0:d^2≤(5/100:ℝ)^2:=pow_le_pow_left₀ hd hd5 2
      have hySq0:y^2≤(75/1000:ℝ)^2:=pow_le_pow_left₀ hy hy75 2
      unfold mixedB mixedGap
      nlinarith only [hf,hy15,hd5,hdSq0,hySq0,sq_nonneg y]
     ·left
      have hx72le:x≤72/100:=le_of_lt (lt_of_not_ge hx72)
      by_cases hf:2*x≤1-y
      ·have hy10:y≤1/10:=by linarith only [hx45,hf]
       have hySq10:y^2≤(1/10)*y:=by
        nlinarith only [mul_nonneg hy (sub_nonneg.mpr hy10)]
       have hd2y:d^2≤(1/2)*y:=by linarith only [hdSq,hC2ge]
       rw [mixedA_first hs hf,mixedGap]
       nlinarith only [sq_nonneg (x-1/2),hySq10,hd2y,hy]
      ·have hxprod:(28/100)*y≤(1-x)*y:=
          mul_le_mul_of_nonneg_right (by linarith only [hx72le]) hy
       have hbox:0≤(y-(1/10)*d)*((3/2)*d-y):=
          mul_nonneg (sub_nonneg.mpr hC2ge) (sub_nonneg.mpr hy15)
       have hmono:0≤(y-(1/10)*d)*((28/100)-(1232/1000)*d):=
          mul_nonneg (sub_nonneg.mpr hC2ge) (by linarith only [hd5])
       rw [mixedA_second hs hf,mixedGap]
       nlinarith only [hxprod,hbox,hmono,hdSq,hySq,hd]

private lemma mixed_bracket_margin {d x y S:ℝ}
    (hd:0≤d)(hd5:d≤5/100)(hx:1/2-d≤x)(hy:0≤y)(hs:x+y≤1)
    (hS1:1235/1000≤S)(hS2:S≤1645/1000):
    x-x^2/2+(y-y^2-(57/100)*x+(57/200)*x^2)*S+
      fInt (1-y) x+d^2/2 ≤1/2-mixedGap d y:=by
  have hx45:45/100≤x:=by linarith only [hx,hd5]
  have hx1:x≤1:=by linarith only [hs,hy]
  have hy55:y≤55/100:=by linarith only [hx45,hs]
  have hS0:0≤S:=by linarith only [hS1]
  have hxval:(34875/100000:ℝ)≤x-x^2/2:=by
    have hp:=mul_nonneg (sub_nonneg.mpr hx45)
      (show 0≤1-(x+(45/100:ℝ))/2 by linarith only [hx1])
    nlinarith only [hp]
  have hdSq:d^2≤(5/100:ℝ)^2:=pow_le_pow_left₀ hd hd5 2
  have hySq:y^2≤(55/100:ℝ)^2:=pow_le_pow_left₀ hy hy55 2
  have hgap:mixedGap d y≤1/1000:=by unfold mixedGap;linarith only [hdSq,hySq]
  have hbracket:y-y^2-(57/100)*x+(57/200)*x^2≤y-y^2-(1987875/10000000):=by
    nlinarith only [hxval]
  have hprod:=mul_le_mul_of_nonneg_right hbracket hS0
  have hnot:¬1-y<x:=by linarith only [hs]
  by_cases hf:2*x≤1-y
  ·have hy10:y≤1/10:=by linarith only [hx45,hf]
   have hySq10:y^2≤(1/10)*y:=by
    nlinarith only [mul_nonneg hy (sub_nonneg.mpr hy10)]
   have hbase:x-x^2/2+fInt (1-y) x≤1/2:=by
    unfold fInt
    rw [if_neg hnot,if_pos hf]
    nlinarith only [sq_nonneg (x-1/2),hySq10,hy]
   have hneg:y-y^2-(57/100)*x+(57/200)*x^2≤-(98/1000):=by
    nlinarith only [hbracket,hy10,sq_nonneg y]
   have hnegb:=mul_le_mul_of_nonneg_right hneg hS0
   nlinarith only [hbase,hnegb,hS1,hdSq,hgap]
  ·have hsumprod:y^2≤(1-x)*y:=by
    nlinarith only [mul_nonneg hy (show 0≤1-x-y by linarith only [hs])]
   have hbase:x-x^2/2+fInt (1-y) x≤1/2-y^2/2:=by
    unfold fInt
    rw [if_neg hnot,if_neg hf]
    nlinarith only [hsumprod]
   -- Complete the square with a uniform rational coefficient bound.
   have hquad:S*y-(S+1/2)*y^2≤(192/1000)*S:=by
    have hnn:0≤S*((768/1000)*(S+1/2)-S):=
      mul_nonneg hS0 (by linarith only [hS2])
    have hcertificate:0≤4*(S+1/2)*((S+1/2)*y^2-S*y+(192/1000)*S):=by
      nlinarith only [sq_nonneg (2*(S+1/2)*y-S),hnn]
    have hq:=nonneg_of_mul_nonneg_right hcertificate
      (show 0<4*(S+1/2) by linarith only [hS0])
    linarith only [hq]
   nlinarith only [hbase,hprod,hquad,hS1,hdSq,hgap]

private lemma mixed_step2_bound {m y d:ℝ}(mod2:Bool)(hm:45/100≤m)
    (hy:0≤y)(hy1:y≤1)(hd:d=max 0 (1/2-m)):
    fInt (if mod2 then 1/2 else max (1-y) y/2) m≤d^2/2:=by
  let L:ℝ:=if mod2 then 1/2 else max (1-y) y/2
  have hL0:0≤L:=by
    dsimp [L]
    split_ifs
    ·norm_num
    ·exact div_nonneg (hy.trans (le_max_right _ _)) (by norm_num)
  have hL2:L≤1/2:=by
    dsimp [L]
    split_ifs
    ·exact le_rfl
    ·have hmax:max (1-y) y≤1:=max_le (by linarith only [hy]) hy1
     linarith only [hmax]
  have hmono:=Wf hL0 hL2 (show 0≤m by linarith only [hm])
  have hf:fInt (1/2) m≤d^2/2:=by
    by_cases hmhalf:m≤1/2
    ·have hd':d=1/2-m:=by rw [hd,max_eq_right (by linarith only [hmhalf])]
     have hfirst:¬(1/2:ℝ)<m:=not_lt.mpr hmhalf
     have hsecond:¬2*m≤(1/2:ℝ):=by linarith only [hm]
     unfold fInt
     rw [if_neg hfirst,if_neg hsecond,hd']
    ·have hzero:fInt (1/2) m=0:=W9 (by linarith only [hm]) (le_of_lt (lt_of_not_ge hmhalf))
     rw [hzero]
     positivity
  exact hmono.trans hf

/-- Strict leading bound with an explicit quadratic margin in the distance
from the only non-strict boundary m≥1/2, y=0. -/
theorem mixed_high_bound (mod2:Bool){m x y:ℝ}(hm:45/100≤m)
    (hmx:m≤x)(hy:0≤y)(hs:x+y≤1):
    CaseBBoundAt (1/2-mixedGap (max 0 (1/2-m)) y) mod2 m x y:=by
  set d:ℝ:=max 0 (1/2-m) with hd
  set S:ℝ:=if mod2 then 1235/1000 else 1645/1000 with hS
  set L:ℝ:=if mod2 then 1/2 else max (1-y) y/2 with hL
  have hd0:0≤d:=by rw [hd];exact le_max_left _ _
  have hd5:d≤5/100:=by rw [hd];exact max_le (by norm_num) (by linarith only [hm])
  have hx:1/2-d≤x:=by
    have h:1/2-m≤d:=by rw [hd];exact le_max_right _ _
    linarith only [h,hmx]
  have hy1:y≤1:=by linarith only [hm,hmx,hs]
  have hS1:1235/1000≤S:=by rw [hS];split_ifs <;> norm_num
  have hS2:S≤1645/1000:=by rw [hS];split_ifs <;> norm_num
  have hS0:0≤S:=by linarith only [hS1]
  have hp3:pnc3Sum m=0:=Ww (show 1/3≤m by linarith only [hm])
  have hp2:fInt L m≤d^2/2:=mixed_step2_bound mod2 hm hy hy1 hd
  have hcoef:((43/100*y)^2/(114/100))*S≤(27/100)*y^2:=by
    have hmul:=mul_le_mul_of_nonneg_left hS2
      (show 0≤(43/100*y)^2/(114/100) by positivity)
    nlinarith only [hmul,sq_nonneg y]
  have hB2:=mixed_bracket_margin hd0 hd5 hx hy hs hS1 hS2
  have hA_or_B:mixedA d x y≤1/2-mixedGap d y ∨
      (m≤1/2 ∧ mixedB d x y≤1/2-mixedGap d y):=by
    by_cases hmhalf:m≤1/2
    ·rcases mixed_AB_margin hd0 hd5 hx hy hs with hA|hB
     ·exact Or.inl hA
     ·exact Or.inr ⟨hmhalf,hB⟩
    ·have hd0':d=0:=by rw [hd,max_eq_left (by linarith only [lt_of_not_ge hmhalf])]
     exact Or.inl (mixedA_large_y hd0 hd5 hx hy hs (by rw [hd0'];linarith only [hy]))
  rcases hA_or_B with hA|⟨hmhalf,hB⟩
  ·right;left
   change x-x^2/2+max ((43/100*y)^2/(114/100)) (y-y^2-(57/100)*x+(57/200)*x^2)*S+
      (fInt (1-y) x+fInt L m+pnc3Sum m)≤1/2-mixedGap d y
   have hA1:x-x^2/2+((43/100*y)^2/(114/100))*S+fInt (1-y) x+d^2/2≤
       1/2-mixedGap d y:=by unfold mixedA at hA;linarith only [hA,hcoef]
   have hmax:max ((43/100*y)^2/(114/100)) (y-y^2-(57/100)*x+(57/200)*x^2)*S≤
       1/2-mixedGap d y-(x-x^2/2)-fInt (1-y) x-d^2/2:=by
     rw [max_mul_of_nonneg _ _ hS0]
     exact max_le (by linarith only [hA1]) (by linarith only [hB2])
   linarith only [hmax,hp2,hp3]
  ·right;right;right;left
   change (m-m^2/2)+S*y*(1-y)+(fInt (1-y) x+fInt L m+pnc3Sum m)≤
     1/2-mixedGap d y
   have hd':d=1/2-m:=by rw [hd,max_eq_right (by linarith only [hmhalf])]
   have hmEq:m=1/2-d:=by linarith only [hd']
   have hSy:S*y*(1-y)≤(1645/1000)*y*(1-y):=
      by simpa only [mul_assoc] using (mul_le_mul_of_nonneg_right hS2 (mul_nonneg hy (sub_nonneg.mpr hy1)))
   unfold mixedB at hB
   rw [hmEq] at hp2 hp3 ⊢
   nlinarith only [hB,hSy,hp2,hp3]

/-- Uniform strictly positive scalar margin outside any fixed neighbourhood
of m≥1/2 and y=0, valid for both parity classes. -/
theorem mixed_bound_away (ε:ℝ)(hε:0<ε):
    ∃δ:ℝ,0<δ ∧ δ≤1/10000000 ∧
      ∀(mod2:Bool){m x y:ℝ},1/12≤m→m≤x→0≤y→x+y≤1→
        (m≤1/2-ε ∨ ε≤y)→CaseBBoundAt (1/2-δ) mod2 m x y:=by
  let δ:ℝ:=min (1/10000000) (ε^2/1000)
  have hδ0:0<δ:=lt_min (by norm_num) (by positivity)
  have hδ1:δ≤1/10000000:=min_le_left _ _
  have hδ2:δ≤ε^2/1000:=min_le_right _ _
  refine ⟨δ,hδ0,hδ1,?_⟩
  intro mod2 m x y hm hmx hy hs haw
  by_cases hm45:m≤45/100
  ·exact CaseBBoundAt_mono (by linarith only [hδ1])
      (mixed_low_cert mod2 hm hm45 hmx hy hs)
  ·have hm45':45/100≤m:=le_of_lt (lt_of_not_ge hm45)
   have hh:=mixed_high_bound mod2 hm45' hmx hy hs
   have hg:ε^2/1000≤mixedGap (max 0 (1/2-m)) y:=by
     unfold mixedGap
     rcases haw with hmε|hyε
     ·have hmax:ε≤max 0 (1/2-m):=
        (show ε≤1/2-m by linarith only [hmε]).trans (le_max_right _ _)
      have hsquare:=pow_le_pow_left₀ hε.le hmax 2
      nlinarith only [hsquare,sq_nonneg y]
     ·have hsquare:=pow_le_pow_left₀ hε.le hyε 2
      nlinarith only [hsquare,sq_nonneg (max 0 (1/2-m))]
   exact CaseBBoundAt_mono (by linarith only [hg,hδ2]) hh

#print axioms mixed_AB_margin
#print axioms mixed_high_bound
#print axioms mixed_bound_away
end Erdos272Licensed
