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
public import Szabo272LicensedPart27

@[expose] public section
namespace Szabo272
open Finset Filter Asymptotics
open Real (log)
namespace CaseBCert
inductive CTree where
 | L (tag:Nat):CTree
 | N (ax:Nat) (mid:Nat) (l r:CTree):CTree
open CTree
def DD:Nat:=27720
def DD2:Nat:=27720*27720
def fInt4 (a b:Nat):Nat :=if a≤ b then 0
 else if 2*b≤ a then a*a-2*b*b
 else 2*(a-b)*(a-b)
def pnc3_4 (m0:Nat):Nat :=fInt4 9240 m0+fInt4 6930 m0+fInt4 5544 m0+fInt4 4620 m0 +fInt4 3960 m0+fInt4 3465 m0+fInt4 3080 m0+fInt4 2772 m0+fInt4 2520 m0
def c4Term (a b:Nat):Nat :=
 let r:=if DD≤ a+b then 0 else DD-a-b
 4*a*b+2*r*r
def boxCheck (mod2:Bool) (m0 m1_0 y0 m_hi m1_hi y_hi tag:Nat):Bool :=if m0>m1_hi || m1_0+y0>DD then tag == 0
 else
  let m_hi:=min m_hi m1_hi
  let m1_0:=max m1_0 m0
  let m1_hi:=min m1_hi (DD-y0)
  let y_hi:=min y_hi (DD-m1_0)
  if m0>m_hi || m1_0>m1_hi || y0>y_hi then tag == 0
  else
   let S_num:Nat:=if mod2 then 247 else 329
   let L2_hi:Nat:=if mod2 then 13860 else (max (DD-y0) y_hi+1)/2
   let p1:=fInt4 (DD-y0) m1_0
   let p2:=fInt4 L2_hi m0
   let p3:=pnc3_4 m0
   let pnc:=p1+p2+p3
   let ym:=max y0 (min y_hi 13860)
   let y1y:=ym*(DD-ym)
   let m1c:=min m1_hi (DD-y0)
   let g4:=4*DD*m1c-2*m1c*m1c+fInt4 (DD-y0) m1c
   match tag with
   | 1=>mod2 && (2*pnc≤ DD2)
   | 2 =>
    (570000*(g4+p2+p3)+1849*S_num*y_hi*y_hi≤1140000*DD2) &&
    ((20000-57*S_num)*(4*DD*m1c-2*m1c*m1c)+20000*pnc+400*S_num*y1y≤40000*DD2)
   | 3=>(200*g4≤271*DD2) && (200*(4*y1y+p1)≤271*DD2)
   | 4=>200*(4*DD*m_hi-2*m_hi*m_hi+fInt4 L2_hi m_hi+p1+p3)+4*S_num*y1y≤400*DD2
   | 5=>200*(DD2+2*DD*m_hi-m_hi*m_hi+pnc)+4*(S_num-200)*y1y≤400*DD2
   | 6 =>
    let cm:=min (DD2+2*DD*m_hi-m_hi*m_hi) (4*DD*m_hi-2*m_hi*m_hi+4*y1y)
    200*(cm+p1)≤271*DD2
   | 7 =>
    let c1:=if 2*m1_0≤ DD-y0 then DD2-2*m1_0*m1_0 else 0
    let c2:=if DD≤2*m1_0 then 2*(DD-m1_0)*(DD-m1_0) else 512265600
    let r3:=if DD≤2*y0+m1_0 then 0 else DD-2*y0-m1_0
    let c3:=4*y1y+2*r3*r3
    let c4:=max (max (c4Term m1_0 y0) (c4Term m1_0 y_hi)) (max (c4Term m1_hi y0) (c4Term m1_hi y_hi))
    200*(4*DD*m_hi-2*m_hi*m_hi+max (max c1 c2) (max c3 c4))≤271*DD2
   | _=>false
def checkTree (mod2:Bool) (m0 m1_0 y0 m_hi m1_hi y_hi:Nat):CTree->Bool
 | L tag=>boxCheck mod2 m0 m1_0 y0 m_hi m1_hi y_hi tag
 | N ax mid l r =>
  let m_hi:=min m_hi m1_hi
  let m1_0:=max m1_0 m0
  let m1_hi:=min m1_hi (DD-y0)
  let y_hi:=min y_hi (DD-m1_0)
  if ax == 0 then
   checkTree mod2 m0 m1_0 y0 mid m1_hi y_hi l && checkTree mod2 mid m1_0 y0 m_hi m1_hi y_hi r
  else if ax == 1 then
   checkTree mod2 m0 m1_0 y0 m_hi mid y_hi l && checkTree mod2 m0 mid y0 m_hi m1_hi y_hi r
  else
   checkTree mod2 m0 m1_0 y0 m_hi m1_hi mid l && checkTree mod2 m0 m1_0 mid m_hi m1_hi y_hi r
def midsLe:CTree->Bool
 | L _=>true
 | N _ mid l r=>decide (mid≤ DD) && midsLe l && midsLe r
namespace T
abbrev a:=N 0
abbrev b:=N 1
abbrev c:=N 2
abbrev u:=L 0
abbrev v:=L 1
abbrev w:=L 2
abbrev x:=L 3
abbrev y:=L 4
abbrev z:=L 5
abbrev p:=L 6
abbrev q:=L 7
def f:CTree:=N 2 16940 (b 19250 (b 13603 (c 11293 (b 6074 (c 7528 (c 5018 (c 1672 (a 4192 (b 4192 w (a 2937 (c 836 y (b 5446 w (c 1393 y (b 5760 w y)))) (b 5133 w (c 836 (c 557 y y) w)))) w) (c 2787 w (a 4819 (c 3530 w (b 4819 x (c 4274 w (a 3146 (c 4646 w (b 5446 x w)) w)))) w))) (c 6691 (c 5854 (c 5296 (c 5110 (c 5048 (b 4819 x w) x) x) x) x) x)) (c 9410 (c 8782 (c 8155 x x) x) (c 10351 (c 9880 x x) x))) (c 7528 (a 7392 (b 11093 (c 5018 (a 5698 (b 7747 (c 1672 (a 4568 (a 3815 (c 557 y (c 928 y (b 7189 (a 3313 (c 1300 y (a 2978 y y)) (c 1300 y (b 6817 w y))) (a 3062 y (c 1300 y y))))) (c 557 y (c 928 y (b 6910 w (c 1300 y (a 4066 y w)))))) (c 1114 (c 371 y (b 6910 w (c 742 y (a 4944 y w)))) w)) (a 4568 (c 3345 (a 3815 (b 7189 (a 3313 (c 2787 (b 6817 (c 2229 (a 2811 (b 6321 w (c 1950 y (a 2560 y w))) w) w) (c 2043 (a 2811 y (a 3145 y w)) (a 2811 (c 2539 (c 2208 y (a 2644 (c 2373 y (b 7065 w q)) w)) w) w))) w) w) (c 2787 (a 3313 (c 2043 (a 2811 y (a 3145 y y)) (a 2978 (c 2291 (a 2755 y y) (a 2755 (c 2621 (a 2532 q (c 2456 y (b 7375 w q))) q) (b 7468 w (c 2539 (c 2456 y y) w)))) (c 2291 (c 2208 y y) w))) (c 2043 (c 1857 y (b 7561 w y)) w)) (a 2811 (a 2560 (b 7468 w q) w) w))) w) (c 4181 w (c 4739 w w))) (c 3345 w w))) (c 1672 (a 4568 (c 557 y (b 9977 (a 3815 (c 1114 y (a 3313 y y)) (c 1300 y (a 4066 y y))) (a 3815 y y))) (c 557 y (c 928 y (b 9977 (b 9233 (b 8737 (a 4944 (c 1424 y (b 8242 w y)) (c 1300 (a 5446 y w) w)) (c 1300 y (a 5133 y (a 5509 y w)))) (c 1424 y (a 4944 y y))) (a 4944 y y))))) (a 4568 (b 9977 (c 3345 (a 3815 (b 9233 (c 2787 (a 3313 (b 8737 (c 2043 (a 2978 y y) (a 2978 (c 2291 y (b 8242 (a 2644 q (c 2539 (a 2866 y y) q)) q)) (c 2291 y (b 8242 (c 2456 (a 3145 y y) (c 2676 (a 3201 (c 2566 y (b 7912 w q)) w) w)) (c 2539 y q))))) (c 2415 (c 2043 y q) q)) (b 8737 (c 2043 (a 3480 y y) (b 8242 (c 2415 (a 3647 (c 2229 y (a 3480 y w)) w) w) (c 2291 (a 3480 y y) (a 3480 (c 2539 y (b 8489 w q)) (c 2539 (c 2415 y (b 8572 w y)) w))))) (c 2043 y (c 2291 y (c 2456 y (a 3480 q (c 2566 y (a 3647 q (b 8985 w (c 2713 y w)))))))))) (a 2811 q (b 8737 (a 3313 (b 8077 w (c 3066 (c 2880 q q) q)) w) (a 3313 q (c 3066 (a 3647 q w) w))))) (c 2787 (a 2811 q (c 2043 y (a 3313 q (c 2415 y (c 2601 y q))))) (c 3066 q q))) (b 9233 (c 2787 (b 8737 (c 2415 (b 8242 (c 1919 (a 4066 y w) w) (a 4066 (c 2043 y (c 2229 y w)) (c 2043 (c 1919 y (a 4400 y w)) w))) w) (c 2043 (a 4317 y y) (a 4066 (c 2291 y (c 2621 (c 2456 y (b 9067 w y)) w)) (c 2415 (a 4400 (c 2229 y (b 9067 w y)) w) w)))) w) (c 2787 (c 2043 y (a 4066 (c 2415 y (c 2663 y (a 3898 y y))) (c 2291 y (b 9481 (a 4317 (c 2539 y w) w) (c 2456 y (a 4400 (c 2621 y (a 4233 y w)) (c 2621 w w))))))) (a 4191 (c 3066 (a 4065 (b 9481 w q) w) w) w)))) (a 3815 (b 9233 (a 3313 (c 4460 (c 4088 (a 2811 q (b 8737 w q)) q) w) w) (c 4460 (a 3313 q (c 3716 q w)) q)) w)) (c 3345 (a 3815 (c 2787 (c 2229 q q) q) (c 2229 y (b 10721 (c 2601 (a 4317 y y) (a 4066 (c 2849 y q) (b 10225 (c 2973 (c 2725 y (a 4317 q w)) w) (c 2849 (a 4400 y y) (c 3179 (a 4400 q w) w))))) (c 2601 y (c 2973 q q))))) (a 3062 q (c 4460 (a 3564 q (c 3902 (a 4066 q (c 3530 w w)) w)) (a 4066 q w))))) (c 3345 (b 9977 (c 2508 (b 8490 w (b 9481 (a 5133 (c 2090 (b 8820 w (c 1881 y (a 4850 y w))) w) w) (a 4944 (c 2090 y (c 2299 y (a 4693 y w))) (c 2090 (c 1881 y (a 5321 y w)) w)))) w) (c 2787 (a 4944 (c 2229 y (c 2508 y (b 10721 (a 4818 (b 10349 (c 2601 w w) y) w) y))) (b 10721 (c 2415 (c 1919 y (c 2084 y (a 5321 (c 2304 y y) w))) w) (c 2043 y (c 2291 y (a 5321 (c 2539 y w) w))))) (a 4944 (a 4693 (b 10721 w (c 3066 y w)) w) w))) w)))) (c 2509 (b 7747 (a 6262 (c 836 (c 418 y w) w) w) (b 9977 (c 1672 (b 9233 (c 1114 (a 6545 (c 557 y (c 835 y (b 8737 w y))) (c 557 (c 371 y y) w)) w) (c 557 y (a 6545 (c 1114 y (a 6262 (c 1486 y w) w)) (c 1114 (c 928 y w) w)))) w) (c 1672 (c 557 y (c 928 y (c 1176 y (a 6262 y (a 7015 (c 1424 y (b 10721 w y)) w))))) (a 6262 (c 2090 (c 1881 y (b 10721 w y)) w) w)))) w)) (a 5698 (b 7747 (a 4568 (c 6273 (a 3815 (b 7189 (a 3313 (c 5436 (a 2644 q w) (b 6817 (b 6321 x (a 2644 q (c 5715 w (b 6569 x (a 2978 q (c 5994 w w)))))) (a 2811 q (c 5854 w (a 3145 q w))))) (c 5645 w (b 6445 x w))) (c 5436 w (a 3313 (a 2978 q (c 5994 w w)) w))) (c 5436 w w)) (b 6910 x (a 3815 (a 2811 q (c 6691 (a 3313 (c 6482 q q) w) (b 7328 x (c 7249 (a 3313 q (c 6970 w w)) x)))) (c 6900 w (b 7328 x w))))) (c 6273 w (c 6900 w w))) (a 4568 (b 9977 (c 6273 (a 3815 (c 5436 w (a 3062 q (b 9233 w w))) w) (a 3062 q (c 6691 w (b 9233 (a 4066 (c 6970 w (b 8737 (a 3731 (a 3396 q (c 7249 w w)) w) w)) w) w)))) (c 6273 (a 3062 q w) (a 3062 q w))) (c 6273 w w))) (c 6273 w w))) (c 5018 (a 5698 (c 1672 (a 4004 y (c 1114 y y)) (a 4568 (c 3345 (a 3439 q (c 2787 (c 2229 y q) q)) (a 3439 q (c 4460 (c 3902 q q) q))) (c 3902 (b 11929 (c 2787 (c 2229 y (c 2415 y (a 5133 y (c 2663 y w)))) (c 3344 (a 5133 (c 3158 (c 2972 y (a 4944 q w)) w) w) w)) (c 2415 y (b 13045 (c 2910 (a 5321 y y) (c 3571 (a 5321 (a 4819 q (c 3240 y w)) w) w)) (c 3158 y (a 5133 q w))))) w))) (c 3345 (c 1672 (c 836 y (b 11929 (c 1393 y (a 6545 y y)) y)) (c 2787 (b 11929 (c 2415 (a 6827 (c 1919 y (a 6262 (c 2249 y w) w)) w) w) (a 6545 (c 2229 y (b 12766 (a 5980 y w) y)) (c 2043 y w))) w)) w)) (a 4851 (a 3157 q (c 6273 (a 3721 q w) w)) w))) (c 5018 (c 2509 (c 1672 (b 10497 (c 836 (b 8944 w (a 9462 (a 8082 (c 418 y (c 627 y (b 9720 w y))) (c 418 (b 9461 w (a 8542 y (b 9979 w (c 209 y w)))) w)) w)) w) (a 10780 (a 8521 (c 557 y (b 12050 (c 1300 (c 804 y (c 969 y (a 7956 (b 11014 w y) w))) w) (c 1300 y (a 7768 y w)))) (c 1114 (b 12050 (c 742 (a 9650 (c 371 y (b 11532 (c 618 (a 9273 y w) w) y)) (c 371 (b 11273 (c 185 (a 10215 y w) w) (a 10215 y (c 185 y (b 11661 w y)))) w)) w) (c 371 y (a 9650 (c 866 y (b 12826 w y)) (c 618 (b 12567 (a 10026 y w) y) w)))) w)) (c 557 (c 371 (b 11721 (c 123 (a 11093 (b 11407 w y) w) w) (b 12348 (c 185 (a 11825 (a 11128 y (c 123 (a 11476 y (b 12139 w y)) w)) w) w) (a 11344 (c 185 y y) (c 247 (b 13184 (a 11720 (c 123 y y) (c 164 (b 12905 (c 109 (a 11971 y (c 72 (b 12719 (c 36 (a 12306 y w) w) y) w)) w) (c 82 y y)) w)) (c 82 y y)) w)))) w) w))) w) w) w)) (a 9086 (b 11093 (a 4568 (b 7747 (c 9410 x x) (c 9410 (b 9977 (a 3815 (a 2811 q (b 9233 (c 8155 (a 3313 q (b 8737 (b 8242 (c 7841 (a 3480 q w) x) (c 7841 w (a 3480 q w))) (c 7841 w w))) (b 8490 x (c 8991 (a 3313 q (c 8712 (a 3480 q (c 8433 w w)) (b 8985 x w))) x))) (c 8155 (a 3313 q w) (a 3145 q (c 8573 w (c 8852 w (a 3591 (a 3368 q (c 9224 w w)) w))))))) (b 9233 (c 8155 (c 7841 w w) (b 8490 x (c 8782 w (b 8737 x w)))) (c 8469 w (c 9096 w w)))) (a 3062 q (c 8155 w (a 3815 (c 8782 w (a 3313 q w)) w)))) (b 9420 x (a 3815 (a 2811 q (c 10665 (b 10256 (c 10037 (b 9838 x (a 3313 (a 3145 q (c 9828 w w)) w)) x) (c 9828 (a 3145 q w) (a 3313 (a 2978 q (c 10386 (c 10200 w w) w)) w))) (b 10535 x (a 3145 p w)))) (c 10665 (c 9828 w w) w))))) (b 7747 (c 9410 x x) (a 6074 (c 9410 (b 9977 (c 8469 w (b 8490 x w)) w) (b 9420 x (c 10665 w w))) (c 9410 w (b 9977 w w))))) (a 5698 (c 9410 (a 4004 (a 3157 q (c 8155 w w)) w) (a 4004 (a 3157 p (c 10351 w w)) w)) w)) w))) (b 9838 x (a 5698 (b 11093 x (a 4004 p (c 14849 w w))) w))) (c 4705 (a 7392 (b 16426 (a 5698 (c 1568 y (a 3439 q (c 2613 y (a 4192 q (c 3310 y (a 4694 q (c 3775 y (a 5028 q (c 4240 (b 14544 w y) w))))))))) (c 1568 y (c 3659 (c 2265 y (c 2729 y (a 6545 (c 3349 y w) w))) w))) (c 1568 y (a 4004 p (c 2613 y (a 5133 q (c 3659 y (a 5886 y (a 6639 (b 17367 w y) w)))))))) (c 3136 (b 16426 (c 2090 (a 10780 (c 696 y (a 8521 (c 1393 y y) (c 1393 (b 14544 (a 9650 y w) y) w))) (c 696 (b 15014 (c 348 y w) y) w)) w) (c 1045 y (a 10780 (c 1742 y (a 8521 y w)) w))) w)) (a 7392 (c 7842 (b 16426 (a 5698 (a 3439 q (c 6273 (a 4192 q (a 5196 (c 5227 q (a 4694 (b 14544 w q) w)) w)) (a 4568 (a 4003 q (b 15485 w (c 7057 (c 6665 q w) w))) w))) w) (a 5698 (a 3439 p (c 6273 (a 4568 q (b 18308 (b 17680 (c 5489 (a 5321 q w) (a 5133 (c 6011 q (a 4944 q w)) w)) (c 5227 y (a 4944 q (c 5575 y (a 5321 (c 6040 z z) w))))) (c 5227 y (a 4944 q (c 5750 z (a 5321 z z)))))) (a 4192 p (b 18308 (b 17680 (a 5196 (c 7057 (a 4861 (a 4415 q (b 16844 w (b 17401 (a 4638 (c 6665 q p) w) (a 4712 p (c 6665 w w))))) w) (a 4694 (b 16844 w p) w)) w) (a 4694 p (c 7057 (a 5196 (c 6665 (a 4945 z z) (a 4945 z w)) w) (a 5028 p w)))) (a 4945 p (c 7057 (a 5447 (c 6665 z (a 5112 z z)) z) (a 5196 p (b 18936 (a 5447 (c 7449 z (b 18726 w z)) w) (c 7318 z (a 5447 z z)))))))))) (c 6273 (b 17838 w (a 6545 (c 5750 (a 6121 (b 18308 w z) w) w) w)) (c 7057 w w)))) (c 12025 (b 16426 (a 5698 (a 3439 p (c 9236 (a 4192 (b 14544 w p) w) (b 14544 w (a 4568 p (c 10165 w w))))) w) (a 4851 p (c 9568 (a 6545 (b 17367 w (b 17994 (a 5415 (c 8705 w (c 9136 w w)) w) (c 8992 (a 5980 (a 5227 p (b 18412 w (c 8608 (a 5729 (b 18970 (a 5478 (a 5352 p (b 18784 w (c 8225 w (c 8416 w w)))) w) (a 5394 p (c 8352 (a 5617 (c 8097 z (a 5505 z z)) w) (a 5617 (b 19156 (a 5505 (c 8480 z (a 5449 z z)) w) (a 5468 z (a 5542 z (c 8458 w w)))) w)))) w) (a 5603 (a 5415 p (b 18878 w (b 18995 w (b 19073 w w)))) w)))) w) (a 5698 (a 5415 p (b 18361 w w)) w)))) w) (a 6121 (c 10431 (a 5274 p w) w) w)))) (a 4851 p w))) (c 10979 (c 7842 w (b 17367 w w)) w)))) (a 7392 (b 24896 (c 4235 (a 4851 p (c 2823 y y)) (a 4004 p (b 22073 (c 6352 (a 5698 (c 5293 y (a 4851 p (c 5999 z z))) (b 21132 (c 4940 (a 6545 y z) (b 20504 (a 6545 (c 5646 z (a 6121 z z)) (c 5646 z w)) (a 6262 z (c 5881 z (a 6827 z z))))) (c 4940 y (a 6827 (c 5881 z z) z)))) (a 5133 p (a 5886 (b 19956 (c 7058 (a 5384 z z) (c 7528 (a 5509 z z) (a 5384 p (c 7842 (a 5635 z z) (b 19668 (c 8051 (a 5635 z z) (a 5635 (b 19528 (c 8190 z (a 5551 (a 5495 z z) z)) z) (c 8330 (a 5760 z (b 19459 w z)) (a 5718 z w)))) (a 5635 z z)))))) (b 20897 (c 6822 z (b 20583 (a 5384 z (b 20269 (c 7293 z (a 5635 z z)) z)) z)) z)) (b 19956 (a 6890 (c 7058 (a 6220 z w) (c 7528 (a 6220 z w) (a 6555 (c 8156 (a 6220 (b 19485 w (c 7737 z (c 8016 (a 6108 z w) w))) w) w) w))) w) (a 6890 (b 20897 (c 7058 (a 6388 z (b 20269 w z)) (a 6555 (a 6109 z (b 20309 (c 7411 z (a 6332 z z)) z)) (b 20309 w z))) (a 6555 z z)) (c 7058 (c 6822 z w) w)))))) (a 6262 (a 5133 y z) z)))) y) (b 24896 (c 4235 (c 1411 y (b 22073 (a 10780 (c 2352 y (a 9650 (c 3293 y (a 8521 z w)) w)) (c 2352 w w)) (c 2352 y (a 9086 z (a 10215 z (c 3607 (b 23484 w (a 11721 z (b 24425 w w))) w)))))) (a 10780 (b 22073 (c 6352 (a 9086 (b 20191 w (c 4940 (b 21132 w z) (a 8521 (b 20818 w (c 5646 z (b 21445 w (a 8144 z w)))) w))) w) (b 20309 w (b 20838 w w))) (a 8521 (c 5176 z z) (c 5176 (c 4862 (a 9650 z w) w) w))) (c 6352 (c 4940 w w) w))) (a 10780 y z)))) x
def t:CTree:=N 2 16940 (b 19250 (b 13603 (c 11293 (b 6074 (c 7528 (c 5018 (c 1672 (a 4192 (b 4192 w (a 2937 (c 1114 y y) (b 5133 w (c 836 y (a 3355 y w))))) w) (a 4192 (b 4192 (c 3345 w x) (c 3345 (c 2229 (c 1857 (a 2937 y w) w) w) (b 4819 x (c 3902 w (a 3564 (c 4274 w (b 5446 x (a 2937 (c 4646 w (c 4894 w w)) w))) w))))) (c 3345 w w))) (c 6691 (c 5854 (c 5296 (c 5110 (c 5048 (a 3564 (c 5028 (c 5021 (b 4819 x (b 5237 w w)) x) x) w) x) x) x) x) x)) (c 9410 (c 8782 (c 8155 x x) x) (c 10351 (c 9880 x x) x))) (c 7528 (a 7392 (b 11093 (c 5018 (a 5698 (b 7747 (c 1672 (a 4568 (a 3815 (c 836 y (a 3313 y y)) (c 836 y (c 1393 y y))) (c 1114 (c 557 y (b 7189 w y)) w)) (a 4568 (c 3345 (a 3815 (b 7189 (c 2787 (a 3313 (c 2043 y (b 6817 (a 2978 (c 2415 y (b 6569 w y)) w) (c 2415 y (a 2978 y w)))) (c 2043 y w)) (a 2811 (b 6817 w (c 3159 y w)) w)) (c 2787 (a 3313 (c 2229 y (a 2978 y y)) (c 2229 y (c 2601 y w))) (a 3313 (a 2644 y (a 3090 (c 3159 y y) w)) w))) (c 2229 (a 4066 (b 7189 w y) w) w)) (a 3815 (b 7189 (c 3902 w (a 3313 (c 4274 w (c 4522 w (a 2811 (c 4852 (b 6445 w q) q) w))) w)) (c 4460 (a 2811 (c 3902 (c 3530 q q) w) w) (a 2811 q w))) (b 7189 w w))) (c 3345 w w))) (c 1672 (a 4568 (c 836 y (a 3815 y y)) (c 836 y (b 8862 (c 1393 y (a 4944 y y)) y))) (a 4568 (b 9977 (c 3345 (a 3815 (b 9233 (c 2787 (a 2811 y (c 2229 y (a 3313 y y))) (a 2811 y (a 3145 y (c 2973 y (a 3480 y (b 8242 w y)))))) (c 2508 y (a 3313 y y))) (b 9233 (c 2787 (c 2043 y (c 2291 y (b 8737 (b 8077 w (c 2539 y (a 4066 y w))) y))) (b 8490 w (a 4317 (c 3066 y (b 8861 w y)) w))) (c 2508 y (c 3066 y (a 4066 y y))))) (a 3815 (b 9233 (c 4460 (a 3313 (c 4088 (a 2811 q (b 8737 (c 3840 (c 3592 (a 3145 y y) q) q) q)) q) (c 4088 (b 8490 w (b 8737 (c 3592 (a 3480 y w) w) (c 3840 (c 3592 y q) q))) w)) (a 3062 q w)) (c 4460 (a 3313 q (c 3902 (c 3530 y y) q)) q)) (c 4181 (b 8862 w (c 3902 (a 4317 (b 9233 w (c 3623 y (b 9605 w y))) w) w)) w))) (c 3345 (a 3062 y (c 2508 y (a 4066 y y))) (a 3062 q (c 4460 (a 3564 q (b 10721 (c 4088 (a 3898 y (c 3716 y (a 4344 y y))) (a 4233 q w)) (c 3902 y (a 4233 y y)))) (a 4066 q w))))) (c 3902 (b 9977 (c 3158 (b 9233 (c 2662 (b 8242 w (a 4944 (c 2332 y (b 8737 w y)) (c 2167 (a 5321 y w) w))) w) (c 2167 y (a 4944 (c 2827 y y) (c 2662 (a 5446 y w) w)))) w) (c 2415 y (c 2910 (a 5321 y y) (a 4944 (c 3406 y (b 10349 w y)) (c 3406 (a 5321 (b 10349 w y) w) w))))) w)))) (c 3345 (b 7747 (a 6262 (c 1115 (c 371 y w) w) w) (b 9977 (c 2230 (b 9233 (c 1486 (a 6545 (c 743 y (c 1114 y (b 8737 w y))) (c 743 (c 495 y y) w)) w) (c 743 y (a 6545 (c 1486 y (c 1858 y w)) (c 1238 y w)))) w) (c 1672 (c 836 y (c 1393 y y)) (c 2787 (a 6827 (c 2043 y (a 6262 (c 2539 y w) w)) w) w)))) w)) (a 5698 (b 7747 (a 4568 (c 6273 (a 3815 (b 7189 (a 3313 (c 5436 (a 2644 q (a 3090 (c 5157 w (b 6631 (b 6352 w w) q)) w)) (b 6817 (b 6321 x (a 2644 q (c 5994 (a 3090 (c 5808 (a 2941 q (b 6569 w w)) q) (c 5808 w w)) (a 3090 q (b 6569 w w))))) (a 2811 q (c 5715 w (a 3062 q (c 6087 w w)))))) (c 5645 w (c 5959 w (b 6817 w w)))) (a 3313 (c 5854 (a 2811 q (c 5436 w (a 3145 q w))) q) (c 5645 w (c 6063 w w)))) (c 5645 w (b 7189 w w))) (b 6910 x (a 3815 (a 2811 q (c 6691 (a 3145 q (a 3591 (b 7328 (a 3442 (c 6551 (b 7119 w w) q) w) (a 3368 q (b 7537 w w))) w)) (b 7328 x (c 7249 (a 3313 q (c 6877 w (a 3647 (c 7001 w (a 3480 q (b 7537 w w))) w))) x)))) (c 6691 w (b 7328 x (c 7249 w w)))))) (c 6273 w (c 6900 w w))) (a 4568 (b 9977 (c 6273 (a 3815 (a 2811 q (b 9233 (b 8737 (c 5436 (a 3145 q w) (a 3145 q (c 5854 w (b 8242 w w)))) (c 5645 w (a 3145 q w))) (c 5645 q q))) (c 5645 w (b 9233 w w))) (a 3062 q (b 9233 (a 4066 (b 8737 (c 6691 (a 3564 (c 6482 q q) w) (a 3731 (a 3285 q (b 8242 (c 7249 (c 6877 w (a 3508 q (b 7912 w w))) (a 3582 q (b 7912 w w))) (c 6970 q (a 3582 q (c 7249 w w))))) (c 6970 w (c 7249 w (b 8242 w w))))) (c 6691 (a 3731 q w) (a 3564 q (c 7249 w w)))) (c 6900 w (b 8490 w w))) (a 4066 (a 3396 q (c 6691 w (c 7109 w (b 9481 w w)))) (c 6691 w w))))) (c 6273 (a 3439 q (a 3815 (c 5436 q w) w)) (a 3439 q (c 6900 w (a 3815 q w))))) (c 5854 w (b 9977 (c 6691 w (b 9233 w w)) w)))) (b 9420 (c 6273 w (b 8304 w w)) w))) (c 5018 (a 5698 (c 1672 (a 4568 y y) (a 4568 (c 3345 (a 3439 y (c 2787 y y)) (a 3439 q (c 4460 (c 3902 y q) q))) (c 2787 y (b 11929 (c 4274 (c 3282 y (c 3612 y (a 5133 (c 3832 y y) w))) w) (c 3530 y (c 4026 y (a 5321 (c 4687 y y) w))))))) (c 1672 (c 1114 y y) (c 3902 (b 11929 (c 3158 (c 2167 y (a 6545 (c 2827 y w) w)) w) (c 2415 y (c 3406 (c 2910 y (a 6545 y w)) w))) w))) (a 5698 (a 4568 (a 3062 q (b 11929 (c 6273 (a 3815 q (c 5436 q w)) (a 3564 q w)) (c 6273 (a 4066 q (c 5645 y (b 13045 w y))) (a 3815 q (a 4191 (b 12766 w z) w))))) (c 5854 (c 5296 w w) w)) w))) (c 5018 (c 2509 (b 10497 (c 1254 (b 8944 w (a 9462 (a 8082 (c 627 y (b 9979 w (a 7737 y y))) (c 627 (b 9461 w (a 8542 y (c 313 (b 9979 w y) w))) w)) w)) w) (a 10780 (a 8521 (c 836 y (c 1951 (b 12567 (c 1207 y (a 8144 (b 11532 (c 1579 y w) y) w)) y) w)) (c 1254 (b 12050 (a 9650 (c 418 y (c 975 (b 11532 (c 696 (a 9273 y w) w) y) w)) (c 627 (c 418 (b 11273 (a 10215 (c 209 y w) w) (a 10403 y (c 209 y w))) w) w)) (c 418 y (a 9274 y (c 836 (c 696 y y) w)))) w)) (c 836 (c 418 (b 11721 (c 139 (c 46 (c 15 (a 11093 (b 11250 w y) w) w) w) w) (b 12348 (c 209 (a 11825 (a 11302 y (c 104 (b 12034 w y) w)) w) w) (a 11344 y (c 278 (b 13184 (a 11720 y (c 139 (b 12905 (a 11971 y (c 69 (b 12626 (a 12138 y w) y) w)) y) w)) y) w)))) w) w))) w) (b 10497 w w))) (a 9086 (b 11093 (a 4568 (b 7747 (c 9410 x x) (c 9410 (b 9977 (a 3815 (a 2811 q (b 9233 (c 8155 (a 3313 q (b 8737 (b 8242 (c 7841 (b 7994 x (a 3564 q (c 7632 w w))) x) (a 3480 q (c 7841 (a 3647 q (b 8489 w w)) (a 3591 q (b 8572 (c 7998 w (b 8352 w w)) w))))) (a 3564 q (c 7737 w (c 7946 w (b 8985 w w)))))) (b 8490 x (c 8991 (a 3313 q (c 8712 (a 3480 q (b 8737 (c 8340 (a 3647 (b 8572 x q) w) x) (c 8433 (a 3591 q (b 8985 (c 8340 w w) w)) (b 8985 (c 8572 (a 3591 q w) x) (a 3647 (a 3563 q (c 8619 w w)) w))))) (c 8805 (b 8985 x (a 3564 q w)) x))) x))) (c 8155 (a 3480 q (c 7841 q (b 9481 w w))) (a 3145 q (c 8573 (a 3591 q (b 9605 (c 8433 w w) w)) (c 9131 (a 3368 q (b 9481 (c 8945 (a 3517 q (a 3715 (c 8697 w (c 8821 w w)) w)) (a 3591 (b 9357 x (c 9038 (a 3442 q w) x)) w)) (c 8945 (a 3517 q (a 3715 (b 9811 (c 8759 w w) w) w)) (a 3666 (a 3467 q (b 9729 (b 9563 w w) w)) w)))) (b 9481 x (a 3368 q (b 9729 (a 3666 (c 9317 (a 3566 (b 9563 x (a 3500 (a 3412 q (c 9193 w (b 9646 (c 9234 w w) w))) w)) w) x) w) (a 3591 (a 3516 (c 9270 (a 3417 z z) z) z) w)))))))))) (b 9233 (c 8155 (b 8737 (b 8242 (c 7841 w x) (c 7841 w w)) (c 7841 w w)) (b 8490 x (c 8991 (c 8712 (a 4191 (c 8340 w (b 8861 (c 8464 w w) w)) w) (b 8861 x w)) x))) (c 8155 (b 9481 w w) (c 8573 (b 9481 w w) (c 8852 w (a 4191 (b 9729 (c 9131 w w) w) w)))))) (a 3062 q (c 8155 (a 3815 (c 7841 q q) w) (a 4066 (c 8573 (a 3564 q (b 10349 w w)) (b 10721 (a 3731 (a 3285 q (c 9131 (a 3433 q (b 10225 (c 8852 w (a 3532 z w)) (c 8852 w (b 10473 w w)))) (a 3508 z z))) (c 8991 w (b 10225 w w))) (a 3731 (a 3396 (c 9131 z z) z) w))) (c 8782 w w))))) (b 9420 x (a 3815 (a 2811 q (c 10665 (b 10256 (c 10037 (b 9838 x (a 3145 q (a 3591 (a 3368 (c 9828 z z) z) z))) x) (a 3480 (a 3145 z z) z)) (b 10256 x z))) (c 10037 (b 10256 (a 4191 (b 9838 x (c 9828 w v)) w) v) v))))) (a 7580 (b 7747 (c 9410 x x) (c 9410 (b 9977 (a 6576 (b 9233 (c 8155 w (a 5572 (b 8490 x (c 8573 w w)) w)) (c 8469 w w)) w) (c 8155 w w)) (b 9420 x v))) v)) (a 4568 (c 9410 (a 3062 q (b 11929 (c 8155 (a 3564 q w) (a 4066 (a 3731 (a 3396 (c 8573 z z) z) z) v)) (a 3815 (c 8155 q z) v))) (a 3439 (a 3062 p z) v)) v)) v))) (a 5698 (b 9838 x (a 3439 p v)) v)) (c 9411 (a 7392 (c 3137 (a 4004 y (c 2091 y (a 5698 y y))) (c 6274 (b 16426 (a 5698 (a 3439 q (c 4182 y (a 4192 q (b 15014 (c 5576 (c 5111 y y) v) v)))) (a 6262 (c 4705 y v) v)) (a 4004 y v)) (a 4004 (b 16426 (a 3157 q (c 7842 z v)) z) v))) (c 3137 (b 16426 (c 2091 (a 10780 (c 1045 y (a 9650 y v)) (b 14544 (c 697 (c 464 y w) v) v)) v) v) v)) v)) (a 5698 (c 4235 y v) v)) x
end T
abbrev treeF:=T.f
abbrev treeT:=T.t
theorem okF:checkTree false 2310 2310 0 12474 27720 27720 treeF=true:=by decide
theorem okT:checkTree true 2310 2310 0 12474 27720 27720 treeT=true:=by decide
theorem midsF:midsLe treeF=true:=by decide
theorem midsT:midsLe treeT=true:=by decide
lemma Q7 {a b c:ℝ} (hc:0≤ c):max a b/c=max (a/c) (b/c):=by
 rcases le_total a b with h|h
 ·rw[Yi h,Yi (div_le_div_of_nonneg_right h hc)]
 ·rw[Yk h,Yk (div_le_div_of_nonneg_right h hc)]
lemma Wl {a b c:ℝ} (hc:0≤ c):min a b/c=min (a/c) (b/c):=by
 rcases le_total a b with h|h
 ·rw[Yl h,Yl (div_le_div_of_nonneg_right h hc)]
 ·rw[Yj h,Yj (div_le_div_of_nonneg_right h hc)]
lemma X8 (a b:Nat) :(fInt4 a b:ℝ)/(4*(DD2:ℝ))=fInt ((a:ℝ)/(DD:ℝ)) ((b:ℝ)/(DD:ℝ)):=by
 have hD:(0:ℝ)<(DD:ℝ):=by norm_num[DD]
 have hD2:(DD2:ℝ)=(DD:ℝ)^2:=by norm_num[DD,DD2]
 rw[hD2];unfold fInt4
 by_cases h1:a≤ b
 ·rw[if_pos h1,Nat.cast_zero,zero_div]
  exact (W9 (div_nonneg (Nat.cast_nonneg _) hD.le)
   (div_le_div_of_nonneg_right (by exact_mod_cast h1) hD.le)).symm
 ·rw[if_neg h1]
  have hlt_b:(b:ℝ)/(DD:ℝ)<(a:ℝ)/(DD:ℝ) :=(div_lt_div_iff_of_pos_right hD).mpr (by exact_mod_cast (by omega:b< a))
  unfold fInt;rw[if_neg (not_lt.mpr hlt_b.le)]
  by_cases h2:2*b≤ a
  ·have h2R:2*((b:ℝ)/(DD:ℝ))≤(a:ℝ)/(DD:ℝ):=by
    rw[←mul_div_assoc];exact div_le_div_of_nonneg_right (by exact_mod_cast h2) hD.le
   rw[if_pos h2,if_pos h2R]
   have hsub:2*b*b≤ a*a:=by nlinarith
   rw[Nat.cast_sub hsub];push_cast;field_simp;ring
  ·have h2R:¬ 2*((b:ℝ)/(DD:ℝ))≤(a:ℝ)/(DD:ℝ):=by
    intro h;apply h2
    have:2*(b:ℝ)≤(a:ℝ):=(div_le_div_iff_of_pos_right hD).mp (by simpa [mul_div_assoc] using h)
    exact_mod_cast this
   rw[if_neg h2,if_neg h2R]
   have hle:b≤ a:=by omega
   rw[Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hle];push_cast;field_simp;ring
lemma Kq (m0:Nat) :(pnc3_4 m0:ℝ)/(4*(DD2:ℝ))=pnc3Sum ((m0:ℝ)/(DD:ℝ)):=by
 unfold pnc3_4 pnc3Sum
 simp only[sum_Icc_succ_top (by decide:3≤4),sum_Icc_succ_top (by decide:3≤5),sum_Icc_succ_top (by decide:3≤6),sum_Icc_succ_top (by decide:3≤7),sum_Icc_succ_top (by decide:3≤8),sum_Icc_succ_top (by decide:3≤9),sum_Icc_succ_top (by decide:3≤10),sum_Icc_succ_top (by decide:3≤11),Icc_self,Finset.sum_singleton]
 push_cast;simp only[add_div,X8];norm_num[DD]
lemma Vm {y y0 y1:ℝ} (hy0:y0≤ y) (hy1:y≤ y1) :y*(1-y)≤ max y0 (min y1 (1/2))*(1-max y0 (min y1 (1/2))):=by
 by_cases h1:y1≤1/2
 ·rw[Yl h1,Yi (hy0.trans hy1)];nlinarith
 ·push Not at h1
  rw[Yj h1.le]
  by_cases h2:1/2≤ y0
  ·rw[Yk h2];nlinarith
  ·push Not at h2
   rw[Yi h2.le];nlinarith[sq_nonneg (y-1/2)]
lemma V8 {a a0 a1 b:ℝ} (ha0:a0≤ a) (ha1:a≤ a1) :a*b+(max 0 (1-a-b))^2/2 ≤ max (a0*b+(max 0 (1-a0-b))^2/2) (a1*b+(max 0 (1-a1-b))^2/2):=by
 rcases eq_or_lt_of_le (ha0.trans ha1) with heq|hlt
 ·have:a=a0:=le_antisymm (ha1.trans heq.symm.le) ha0
  rw[this];exact Ym _ _
 ·set t:ℝ:=(a-a0)/(a1-a0)
  have ht0:0≤ t:=div_nonneg (by linarith) (by linarith)
  have ht1:t≤1:=(div_le_one (by linarith)).mpr (by linarith)
  have ha_eq:a=(1-t)*a0+t*a1:=by dsimp only[t];field_simp[sub_ne_zero.mpr hlt.ne'];ring
  set u:=max 0 (1-a0-b);set v:=max 0 (1-a1-b)
  have hm_le:max 0 (1-a-b)≤(1-t)*u+t*v:=by
   refine max_le (by have hu:0≤ u:=Ym _ _;have hv:0≤ v:=Ym _ _;nlinarith) ?_
   have hu:1-a0-b≤ u:=Yn _ _;have hv:1-a1-b≤ v:=Yn _ _
   have:1-a-b=(1-t)*(1-a0-b)+t*(1-a1-b):=by rw[ha_eq];ring
   nlinarith
  have hsq:(max 0 (1-a-b))^2≤(1-t)*u^2+t*v^2:=by
   have h1:=pow_le_pow_left₀ (Ym _ _) hm_le 2
   have h2:((1-t)*u^2+t*v^2)-((1-t)*u+t*v)^2=t*(1-t)*(u-v)^2:=by ring
   have h3:0≤ t*(1-t)*(u-v)^2:=by positivity
   linarith
  have hconv:a*b+(max 0 (1-a-b))^2/2 ≤(1-t)*(a0*b+u^2/2)+t*(a1*b+v^2/2):=by
   have:a*b=(1-t)*(a0*b)+t*(a1*b):=by rw[ha_eq];ring
   linarith
  have hmax1:a0*b+u^2/2≤ max (a0*b+u^2/2) (a1*b+v^2/2):=Ym _ _;have hmax2:a1*b+v^2/2≤ max (a0*b+u^2/2) (a1*b+v^2/2):=Yn _ _;nlinarith
lemma Kr {a a0 a1 b b0 b1:ℝ} (ha0:a0≤ a) (ha1:a≤ a1) (hb0:b0≤ b) (hb1:b≤ b1) :a*b+(max 0 (1-a-b))^2/2 ≤ max (max (a0*b0+(max 0 (1-a0-b0))^2/2) (a0*b1+(max 0 (1-a0-b1))^2/2))
     (max (a1*b0+(max 0 (1-a1-b0))^2/2) (a1*b1+(max 0 (1-a1-b1))^2/2)):=by
 have h1:=V8 ha0 ha1 (b:=b)
 have h2a:a0*b+(max 0 (1-a0-b))^2/2 ≤ max (a0*b0+(max 0 (1-a0-b0))^2/2) (a0*b1+(max 0 (1-a0-b1))^2/2):=by
  have h:=V8 hb0 hb1 (b:=a0);have e1:a0*b=b*a0:=mul_comm _ _
  have e2:1-a0-b=1-b-a0:=by ring
  have e3:a0*b0=b0*a0:=mul_comm _ _
  have e4:1-a0-b0=1-b0-a0:=by ring
  have e5:a0*b1=b1*a0:=mul_comm _ _
  have e6:1-a0-b1=1-b1-a0:=by ring
  rwa[e1,e2,e3,e4,e5,e6]
 have h2b:a1*b+(max 0 (1-a1-b))^2/2 ≤ max (a1*b0+(max 0 (1-a1-b0))^2/2) (a1*b1+(max 0 (1-a1-b1))^2/2):=by
  have h:=V8 hb0 hb1 (b:=a1);have e1:a1*b=b*a1:=mul_comm _ _
  have e2:1-a1-b=1-b-a1:=by ring
  have e3:a1*b0=b0*a1:=mul_comm _ _
  have e4:1-a1-b0=1-b0-a1:=by ring
  have e5:a1*b1=b1*a1:=mul_comm _ _
  have e6:1-a1-b1=1-b1-a1:=by ring
  rwa[e1,e2,e3,e4,e5,e6]
 exact h1.trans (max_le (h2a.trans (Ym _ _)) (h2b.trans (Yn _ _)))
lemma Ve (a b:Nat) :(c4Term a b:ℝ)/(4*(DD2:ℝ)) =((a:ℝ)/(DD:ℝ))*((b:ℝ)/(DD:ℝ)) +(max 0 (1-(a:ℝ)/(DD:ℝ)-(b:ℝ)/(DD:ℝ)))^2/2:=by
 have hD:(0:ℝ)<(DD:ℝ):=by norm_num[DD]
 have hD2:(DD2:ℝ)=(DD:ℝ)^2:=by norm_num[DD,DD2]
 rw[hD2];unfold c4Term;dsimp only
 split_ifs with hle
 ·have hleR:(DD:ℝ)≤(a:ℝ)+(b:ℝ):=by exact_mod_cast hle
  have hneg:1-(a:ℝ)/(DD:ℝ)-(b:ℝ)/(DD:ℝ)≤0:=by
   have:((a:ℝ)+(b:ℝ))/(DD:ℝ)≥1:=(one_le_div hD).mpr hleR
   linarith[add_div (a:ℝ) (b:ℝ) (DD:ℝ)]
  rw[Yk hneg];push_cast;field_simp;ring
 ·have hlt:a+b≤ DD:=by omega
  have hpos:0≤1-(a:ℝ)/(DD:ℝ)-(b:ℝ)/(DD:ℝ):=by
   have:((a:ℝ)+(b:ℝ))/(DD:ℝ)≤1:=(div_le_one hD).mpr (by exact_mod_cast hlt)
   linarith[add_div (a:ℝ) (b:ℝ) (DD:ℝ)]
  rw[Yi hpos]
  have hsub:((DD-a-b:Nat):ℝ)=(DD:ℝ)-(a:ℝ)-(b:ℝ):=by
   rw[Nat.cast_sub (by omega:b≤ DD-a),Nat.cast_sub (by omega:a≤ DD)]
  push_cast;rw[hsub];field_simp;ring
lemma Vz (x:Nat) (hx:x≤ DD) :((4*DD*x-2*x*x:Nat):ℝ)/(4*(DD2:ℝ)) =((x:ℝ)/(DD:ℝ))-((x:ℝ)/(DD:ℝ))^2/2:=by
 have hD:(0:ℝ)<(DD:ℝ):=by norm_num[DD]
 have hD2:(DD2:ℝ)=(DD:ℝ)^2:=by norm_num[DD,DD2]
 have hsub:2*x*x≤4*DD*x:=by nlinarith
 rw[hD2,Nat.cast_sub hsub];push_cast;field_simp;ring
lemma Ks (x:Nat) (hx:x≤ DD) :((DD2+2*DD*x-x*x:Nat):ℝ)/(4*(DD2:ℝ)) =(1+2*((x:ℝ)/(DD:ℝ))-((x:ℝ)/(DD:ℝ))^2)/4:=by
 have hD:(0:ℝ)<(DD:ℝ):=by norm_num[DD]
 have hD2:(DD2:ℝ)=(DD:ℝ)^2:=by norm_num[DD,DD2]
 have hsub:x*x≤ DD2+2*DD*x:=by
  have:x*x≤ DD*DD:=Nat.mul_le_mul hx hx
  dsimp only[DD2,DD] at *;omega
 rw[Nat.cast_sub hsub,Nat.cast_add,hD2];push_cast;field_simp
lemma Kj (m1_0 y0 m1_hi y_hi:Nat) (hy0D:y0≤ DD) (hm1_0D:m1_0≤ DD)
  (_hy_hiD:y_hi≤ DD) (hm1_hiD:m1_hi≤ DD)
  {m1 y:ℝ} (hm1_lo:(m1_0:ℝ)/(DD:ℝ)≤ m1) (hm1_up:m1≤(m1_hi:ℝ)/(DD:ℝ))
  (hy_lo:(y0:ℝ)/(DD:ℝ)≤ y) (hy_up:y≤(y_hi:ℝ)/(DD:ℝ))
  (hy_1y_bd:y*(1-y)≤((max y0 (min y_hi 13860)*(DD-max y0 (min y_hi 13860)):Nat):ℝ)/(DD2:ℝ)) :
  let c1r:ℝ:=if 2*m1≤1-y then 1/4-m1^2/2 else 0
  let c2r:ℝ:=if 1/2≤ m1 then (1-m1)^2/2 else 1/6
  let c3r:ℝ:=y*(1-y)+(max 0 (1-2*y-m1))^2/2
  let c4r:ℝ:=m1*y+(max 0 (1-y-m1))^2/2
  let ym:=max y0 (min y_hi 13860)
  let y1y:=ym*(DD-ym)
  let c1:=if 2*m1_0≤ DD-y0 then DD2-2*m1_0*m1_0 else 0
  let c2:=if DD≤2*m1_0 then 2*(DD-m1_0)*(DD-m1_0) else 512265600
  let r3:=if DD≤2*y0+m1_0 then 0 else DD-2*y0-m1_0
  let c3:=4*y1y+2*r3*r3
  let c4:=max (max (c4Term m1_0 y0) (c4Term m1_0 y_hi)) (max (c4Term m1_hi y0) (c4Term m1_hi y_hi))
  max (max c1r c2r) (max c3r c4r)≤((max (max c1 c2) (max c3 c4):Nat):ℝ)/(4*(DD2:ℝ)):=by
 intro c1r c2r c3r c4r ym y1y c1 c2 r3 c3 c4
 have hD:(0:ℝ)<(DD:ℝ):=by norm_num[DD]
 have hD2:(0:ℝ)<(DD2:ℝ):=by norm_num[DD2]
 have hD2eq:(DD2:ℝ)=(DD:ℝ)^2:=by norm_num[DD,DD2]
 have hm1_nn:0≤ m1:=le_trans (div_nonneg (Nat.cast_nonneg _) hD.le) hm1_lo
 have hc1:c1r≤(c1:ℝ)/(4*(DD2:ℝ)):=by
  dsimp only[c1r,c1]
  split_ifs with h1 h2 h2
  ·have hsub:2*m1_0*m1_0≤ DD2:=by
    have:2*m1_0≤ DD:=by omega
    have:2*m1_0*m1_0≤ DD*DD:=by nlinarith
    exact this
   rw[Nat.cast_sub hsub,hD2eq];push_cast;have hsq:((m1_0:ℝ)/(DD:ℝ))^2≤ m1^2:=pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hD.le) hm1_lo 2
   have heq:((DD:ℝ)^2-2*(m1_0:ℝ)*(m1_0:ℝ))/(4*(DD:ℝ)^2) =1/4-((m1_0:ℝ)/(DD:ℝ))^2/2:=by field_simp;ring
   linarith
  ·exfalso;apply h2
   have h1':2*((m1_0:ℝ)/(DD:ℝ))≤1-(y0:ℝ)/(DD:ℝ):=by linarith
   have h2':(2*m1_0:ℝ)≤((DD-y0:Nat):ℝ):=by
    rw[Nat.cast_sub hy0D]
    have:=Zo h1' hD.le
    have e1:2*((m1_0:ℝ)/(DD:ℝ))*(DD:ℝ)=2*(m1_0:ℝ):=by field_simp
    have e2:(1-(y0:ℝ)/(DD:ℝ))*(DD:ℝ)=(DD:ℝ)-(y0:ℝ):=by field_simp
    linarith
   exact_mod_cast h2'
  ·positivity
  ·norm_num
 have hc2:c2r≤(c2:ℝ)/(4*(DD2:ℝ)):=by
  dsimp only[c2r,c2]
  split_ifs with h1 h2 h2
  ·have hle1:m1≤1:=by
    have:=hm1_up.trans ((div_le_one hD).mpr (by exact_mod_cast hm1_hiD))
    exact this
   have hsq:(1-m1)^2≤(1-(m1_0:ℝ)/(DD:ℝ))^2 :=pow_le_pow_left₀ (by linarith) (by linarith) 2
   have heq:((2*(DD-m1_0)*(DD-m1_0):Nat):ℝ)/(4*(DD2:ℝ)) =(1-(m1_0:ℝ)/(DD:ℝ))^2/2:=by rw[hD2eq,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hm1_0D];push_cast;field_simp;ring
   linarith
  ·have h16:(512265600:ℝ)/(4*(DD2:ℝ))=1/6:=by norm_num[DD2]
   have hle1:m1≤1:=hm1_up.trans ((div_le_one hD).mpr (by exact_mod_cast hm1_hiD))
   push_cast;rw[h16];nlinarith
  ·exfalso;apply h1
   have:(1/2:ℝ)≤(m1_0:ℝ)/(DD:ℝ):=by
    have:(DD:ℝ)≤2*(m1_0:ℝ):=by exact_mod_cast h2
    rw[div_le_div_iff₀ (by norm_num) hD];linarith
   linarith
  ·have h16:(512265600:ℝ)/(4*(DD2:ℝ))=1/6:=by norm_num[DD2]
   push_cast;rw[h16]
 have hc3:c3r≤(c3:ℝ)/(4*(DD2:ℝ)):=by
  have hr3_bd:max 0 (1-2*y-m1)≤(r3:ℝ)/(DD:ℝ):=by
   dsimp only[r3]
   split_ifs with hle
   ·have hleR:(DD:ℝ)≤2*(y0:ℝ)+(m1_0:ℝ):=by exact_mod_cast hle
    have hneg:1-2*y-m1≤0:=by
     have:1≤2*((y0:ℝ)/(DD:ℝ))+(m1_0:ℝ)/(DD:ℝ):=by
      have:=(one_le_div hD).mpr hleR
      linarith[add_div (2*(y0:ℝ)) (m1_0:ℝ) (DD:ℝ),mul_div_assoc (2:ℝ) (y0:ℝ) (DD:ℝ)]
     linarith
    rw[Yk hneg];simp
   ·refine max_le (div_nonneg (Nat.cast_nonneg _) hD.le) ?_
    have hsub:((DD-2*y0-m1_0:Nat):ℝ)=(DD:ℝ)-2*(y0:ℝ)-(m1_0:ℝ):=by
     rw[Nat.cast_sub (by omega:m1_0≤ DD-2*y0),Nat.cast_sub (by omega:2*y0≤ DD)];push_cast;rfl
    rw[hsub,sub_div,sub_div,div_self hD.ne',mul_div_assoc];linarith
  have hsq:(max 0 (1-2*y-m1))^2≤((r3:ℝ)/(DD:ℝ))^2 :=pow_le_pow_left₀ (Ym _ _) hr3_bd 2
  have heq:(c3:ℝ)/(4*(DD2:ℝ))=(y1y:ℝ)/(DD2:ℝ)+((r3:ℝ)/(DD:ℝ))^2/2:=by dsimp only[c3];rw[hD2eq];push_cast;field_simp;ring
  dsimp only[c3r];linarith
 have hc4:c4r≤(c4:ℝ)/(4*(DD2:ℝ)):=by
  have h2d:=Kr hm1_lo hm1_up hy_lo hy_up;dsimp only[c4,c4r]
  rw[Nat.cast_max,Nat.cast_max,Nat.cast_max,Q7 (by positivity),Q7 (by positivity),Q7 (by positivity),Ve,Ve,Ve,Ve,show 1-y-m1=1-m1-y by ring]
  exact h2d
 rw[Nat.cast_max,Nat.cast_max,Nat.cast_max,Q7 (by positivity),Q7 (by positivity),Q7 (by positivity)]
 exact max_le (max_le (hc1.trans ((Ym _ _).trans (Ym _ _)))
            (hc2.trans ((Yn _ _).trans (Ym _ _))))
        (max_le (hc3.trans ((Ym _ _).trans (Yn _ _)))
            (hc4.trans ((Yn _ _).trans (Yn _ _))))
lemma Ke (mod2:Bool) (m0 m1_0 y0 m_hi m1_hi y_hi tag:Nat)
  (hm_hiD:m_hi≤ DD) (hm1_hiD:m1_hi≤ DD) (hy_hiD:y_hi≤ DD)
  (hok:boxCheck mod2 m0 m1_0 y0 m_hi m1_hi y_hi tag=true)
  {m m1 y:ℝ} (hm_lo:(m0:ℝ)/(DD:ℝ)≤ m) (hm_up:m≤(m_hi:ℝ)/(DD:ℝ))
  (hm1_lo:(m1_0:ℝ)/(DD:ℝ)≤ m1) (hm1_up:m1≤(m1_hi:ℝ)/(DD:ℝ))
  (hy_lo:(y0:ℝ)/(DD:ℝ)≤ y) (hy_up:y≤(y_hi:ℝ)/(DD:ℝ))
  (hmm1:m≤ m1) (hy0_nn:0≤ y) (hsum:m1+y≤1) :
  CaseBBoundOK mod2 m m1 y:=by
 have hD:(0:ℝ)<(DD:ℝ):=by norm_num[DD]
 have hD2:(0:ℝ)<(DD2:ℝ):=by norm_num[DD2]
 have hD2eq:(DD2:ℝ)=(DD:ℝ)^2:=by norm_num[DD,DD2]
 have hm0_le_m1hi:m0≤ m1_hi:=by exact_mod_cast (div_le_div_iff_of_pos_right hD).mp (hm_lo.trans (hmm1.trans hm1_up))
 have hm10_y0:m1_0+y0≤ DD:=by
  have h1:((m1_0+y0:Nat):ℝ)/(DD:ℝ)≤1:=by rw[Nat.cast_add,add_div];linarith
  exact_mod_cast (div_le_one hD).mp h1
 unfold boxCheck at hok
 have hc1:(m0>m1_hi || m1_0+y0>DD)=false:=by simp only[Bool.or_eq_false_iff,decide_eq_false_iff_not,not_lt];exact⟨hm0_le_m1hi,hm10_y0⟩
 rw[hc1] at hok;dsimp only at hok;set m_hi':=min m_hi m1_hi;set m1_0':=max m1_0 m0;set m1_hi':=min m1_hi (DD-y0);set y_hi':=min y_hi (DD-m1_0');have hm_hi'D:m_hi'≤ DD:=(Yp _ _).trans hm_hiD;have hm1_hi'D:m1_hi'≤ DD:=(Yp _ _).trans hm1_hiD;have hy_hi'D:y_hi'≤ DD:=(Yp _ _).trans hy_hiD
 have hm_up':m≤(m_hi':ℝ)/(DD:ℝ):=by dsimp only[m_hi'];rw[Nat.cast_min,Wl hD.le];exact le_min hm_up (hmm1.trans hm1_up)
 have hm1_lo':(m1_0':ℝ)/(DD:ℝ)≤ m1:=by dsimp only[m1_0'];rw[Nat.cast_max,Q7 hD.le];exact max_le hm1_lo (hm_lo.trans hmm1)
 have hm1_up':m1≤(m1_hi':ℝ)/(DD:ℝ):=by
  dsimp only[m1_hi'];rw[Nat.cast_min,Wl hD.le]
  refine le_min hm1_up ?_
  rw[Nat.cast_sub (by omega:y0≤ DD),sub_div,div_self hD.ne'];linarith
 have hy_up':y≤(y_hi':ℝ)/(DD:ℝ):=by
  dsimp only[y_hi'];rw[Nat.cast_min,Wl hD.le]
  refine le_min hy_up ?_
  have hm1_0'D:m1_0'≤ DD:=by dsimp only[m1_0'];omega
  rw[Nat.cast_sub hm1_0'D,sub_div,div_self hD.ne'];linarith
 have hm0_le:m0≤ m_hi':=by exact_mod_cast (div_le_div_iff_of_pos_right hD).mp (hm_lo.trans hm_up')
 have hm1_le:m1_0'≤ m1_hi':=by exact_mod_cast (div_le_div_iff_of_pos_right hD).mp (hm1_lo'.trans hm1_up')
 have hy_le:y0≤ y_hi':=by exact_mod_cast (div_le_div_iff_of_pos_right hD).mp (hy_lo.trans hy_up')
 have hc2:(m0>m_hi' || m1_0'>m1_hi' || y0>y_hi')=false:=by simp only[Bool.or_eq_false_iff,decide_eq_false_iff_not,not_lt];exact⟨⟨hm0_le,hm1_le⟩,hy_le⟩
 rw[hc2] at hok;simp only[Bool.false_eq_true,↓reduceIte] at hok
 set S_num:Nat:=if mod2 then 247 else 329
 set L2_hi:Nat:=if mod2 then 13860 else (max (DD-y0) y_hi'+1)/2
 set p1:=fInt4 (DD-y0) m1_0';set p2:=fInt4 L2_hi m0;set p3:=pnc3_4 m0;set pnc:=p1+p2+p3;set ym:=max y0 (min y_hi' 13860);set y1y:=ym*(DD-ym);set m1c:=min m1_hi' (DD-y0);set g4:=4*DD*m1c-2*m1c*m1c+fInt4 (DD-y0) m1c
 set S_pc:ℝ:=if mod2 then 1235/1000 else 1645/1000
 set L2:ℝ:=if mod2 then 1/2 else max (1-y) y/2
 have hS_eq:S_pc=(S_num:ℝ)/200:=by dsimp only[S_pc,S_num];cases mod2 <;> norm_num
 have hS_nn:0≤ S_pc:=by dsimp only[S_pc];cases mod2 <;> norm_num
 have hm_nn:0≤ m:=le_trans (div_nonneg (Nat.cast_nonneg _) hD.le) hm_lo;have hm1_nn:0≤ m1:=le_trans hm_nn hmm1
 have hm_le1:m≤1:=by linarith
 have hm1_le1:m1≤1:=by linarith
 have h1y_ub:1-y≤((DD-y0:Nat):ℝ)/(DD:ℝ):=by
  rw[Nat.cast_sub (by omega:y0≤ DD),sub_div,div_self hD.ne'];linarith
 have hL2_nn:0≤ L2:=by
  dsimp only[L2];cases mod2
  ·exact div_nonneg (le_trans hy0_nn (Yn _ _)) (by norm_num)
  ·norm_num
 have hL2_ub:L2≤(L2_hi:ℝ)/(DD:ℝ):=by
  dsimp only[L2,L2_hi];cases mod2
  ·simp only[Bool.false_eq_true,↓reduceIte]
   have hmax:max (1-y) y≤((max (DD-y0) y_hi':Nat):ℝ)/(DD:ℝ):=by rw[Nat.cast_max,Q7 hD.le];exact max_le (h1y_ub.trans (Ym _ _)) (hy_up'.trans (Yn _ _))
   have hceil:((max (DD-y0) y_hi':Nat):ℝ)≤2*(((max (DD-y0) y_hi'+1)/2:Nat):ℝ):=by
    exact_mod_cast (by omega:max (DD-y0) y_hi'≤2*((max (DD-y0) y_hi'+1)/2))
   have hdiv:=div_le_div_of_nonneg_right hceil hD.le;rw[mul_div_assoc] at hdiv;linarith only[hmax,hdiv]
  ·simp only[↓reduceIte];norm_num[DD]
 have hL2_hiD:L2_hi≤ DD:=by
  dsimp only[L2_hi];cases mod2
  ·simp only[Bool.false_eq_true,↓reduceIte];dsimp only[DD] at *;omega
  ·simp only[↓reduceIte];dsimp only[DD];omega
 have hp1_bd:fInt (1-y) m1≤(p1:ℝ)/(4*(DD2:ℝ)):=by
  rw[show (p1:ℝ)/(4*(DD2:ℝ))=fInt (((DD-y0:Nat):ℝ)/(DD:ℝ)) ((m1_0':ℝ)/(DD:ℝ)) from X8 _ _]
  exact (Wf (by linarith only[hm1_nn,hsum]) h1y_ub hm1_nn).trans
   (Wb (div_nonneg (Nat.cast_nonneg _) hD.le) hm1_lo' (div_nonneg (Nat.cast_nonneg _) hD.le))
 have hp2_bd:fInt L2 m≤(p2:ℝ)/(4*(DD2:ℝ)):=by
  rw[show (p2:ℝ)/(4*(DD2:ℝ))=fInt ((L2_hi:ℝ)/(DD:ℝ)) ((m0:ℝ)/(DD:ℝ)) from X8 _ _]
  exact (Wf hL2_nn hL2_ub hm_nn).trans
   (Wb (div_nonneg (Nat.cast_nonneg _) hD.le) hm_lo (div_nonneg (Nat.cast_nonneg _) hD.le))
 have hp3_bd:pnc3Sum m≤(p3:ℝ)/(4*(DD2:ℝ)):=by rw[show (p3:ℝ)/(4*(DD2:ℝ))=pnc3Sum ((m0:ℝ)/(DD:ℝ)) from Kq _];exact Ki (div_nonneg (Nat.cast_nonneg _) hD.le) hm_lo
 have hpnc_bd:fInt (1-y) m1+fInt L2 m+pnc3Sum m≤(pnc:ℝ)/(4*(DD2:ℝ)):=by dsimp only[pnc];push_cast;simp only[add_div];linarith only[hp1_bd,hp2_bd,hp3_bd]
 have hy1y_bd:y*(1-y)≤(y1y:ℝ)/(DD2:ℝ):=by
  have hmid:=Vm hy_lo hy_up'
  have hhalf:((13860:Nat):ℝ)/(DD:ℝ)=1/2:=by norm_num[DD]
  have hym_eq:max ((y0:ℝ)/(DD:ℝ)) (min ((y_hi':ℝ)/(DD:ℝ)) (1/2))=(ym:ℝ)/(DD:ℝ):=by change max ((y0:ℝ)/(DD:ℝ)) (min ((y_hi':ℝ)/(DD:ℝ)) (1/2)) =((max y0 (min y_hi' 13860):Nat):ℝ)/(DD:ℝ);simp only[←hhalf,Nat.cast_max,Nat.cast_min,Q7 hD.le,Wl hD.le]
  have hymD:ym≤ DD:=by dsimp only[ym];dsimp only[DD] at *;omega
  have hprod:((ym:ℝ)/(DD:ℝ))*(1-(ym:ℝ)/(DD:ℝ))=(y1y:ℝ)/(DD2:ℝ):=by dsimp only[y1y];rw[hD2eq,Nat.cast_mul,Nat.cast_sub hymD];field_simp
  rwa[hym_eq,hprod] at hmid
 have hm1c_eq:m1c=m1_hi':=Yl (Yq _ _)
 have hm1cD:m1c≤ DD:=by omega
 have hg4_bd:(m1-m1^2/2)+fInt (1-y) m1≤(g4:ℝ)/(4*(DD2:ℝ)):=by
  have h1:fInt (1-y) m1≤ fInt (((DD-y0:Nat):ℝ)/(DD:ℝ)) m1 :=Wf (by linarith only[hm1_nn,hsum]) h1y_ub hm1_nn
  have h2:(m1-m1^2/2)+fInt (((DD-y0:Nat):ℝ)/(DD:ℝ)) m1 ≤((m1c:ℝ)/(DD:ℝ)-((m1c:ℝ)/(DD:ℝ))^2/2) +fInt (((DD-y0:Nat):ℝ)/(DD:ℝ)) ((m1c:ℝ)/(DD:ℝ)) :=X0 (by rw[hm1c_eq];exact hm1_up')
    ((div_le_one hD).mpr (by exact_mod_cast hm1cD))
    ((div_le_one hD).mpr (by exact_mod_cast Nat.sub_le DD y0))
  have h3:(g4:ℝ)/(4*(DD2:ℝ)) =((m1c:ℝ)/(DD:ℝ)-((m1c:ℝ)/(DD:ℝ))^2/2) +fInt (((DD-y0:Nat):ℝ)/(DD:ℝ)) ((m1c:ℝ)/(DD:ℝ)):=by dsimp only[g4];rw[Nat.cast_add,add_div,Vz m1c hm1cD,X8]
  linarith only[h1,h2,h3]
 have hhit_m1c:m1-m1^2/2≤((4*DD*m1c-2*m1c*m1c:Nat):ℝ)/(4*(DD2:ℝ)):=by
  rw[Vz m1c hm1cD]
  have hle:m1≤(m1c:ℝ)/(DD:ℝ):=by rw[hm1c_eq];exact hm1_up'
  have hle1:(m1c:ℝ)/(DD:ℝ)≤1:=(div_le_one hD).mpr (by exact_mod_cast hm1cD)
  nlinarith only[hle,hle1]
 have hhit_mhi:m-m^2/2≤((4*DD*m_hi'-2*m_hi'*m_hi':Nat):ℝ)/(4*(DD2:ℝ)):=by
  rw[Vz m_hi' hm_hi'D]
  have hle1:(m_hi':ℝ)/(DD:ℝ)≤1:=(div_le_one hD).mpr (by exact_mod_cast hm_hi'D)
  nlinarith only[hm_up',hle1]
 have hamgm_mhi:(1+2*m-m^2)/4≤((DD2+2*DD*m_hi'-m_hi'*m_hi':Nat):ℝ)/(4*(DD2:ℝ)):=by
  rw[Ks m_hi' hm_hi'D]
  have hle1:(m_hi':ℝ)/(DD:ℝ)≤1:=(div_le_one hD).mpr (by exact_mod_cast hm_hi'D)
  nlinarith only[hm_up',hle1]
 match tag with
 | 1 =>
  simp only[Bool.and_eq_true,decide_eq_true_eq] at hok;left
  refine⟨hok.1,?_⟩
  have hnat:(2:ℝ)*(pnc:ℝ)≤(DD2:ℝ):=by exact_mod_cast hok.2
  have hdiv:(pnc:ℝ)/(4*(DD2:ℝ))≤1/8:=by
   rw[div_le_div_iff₀ (by positivity) (by norm_num)];linarith only[hnat]
  change 3/8+(fInt (1-y) m1+fInt L2 m+pnc3Sum m)≤1/2;linarith only[hpnc_bd,hdiv]
 | 2 =>
  simp only[Bool.and_eq_true,decide_eq_true_eq] at hok;right;left
  have h2a_nat:570000*((g4:ℝ)+(p2:ℝ)+(p3:ℝ))+1849*(S_num:ℝ)*(y_hi':ℝ)*(y_hi':ℝ) ≤1140000*(DD2:ℝ):=by exact_mod_cast hok.1
  have h2b_nat:(20000-57*(S_num:ℝ))*(((4*DD*m1c-2*m1c*m1c:Nat):ℝ)) +20000*(pnc:ℝ)+400*(S_num:ℝ)*(y1y:ℝ)≤40000*(DD2:ℝ):=by
   have hS_lt:57*S_num≤20000:=by dsimp only[S_num];cases mod2 <;> norm_num
   have h0:(((20000-57*S_num)*(4*DD*m1c-2*m1c*m1c)+20000*pnc+400*S_num*y1y:Nat):ℝ) ≤((40000*DD2:Nat):ℝ):=by exact_mod_cast hok.2
   rw[Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hS_lt] at h0;push_cast at h0;exact h0
  have hqa:(m1-m1^2/2)+((43/100*y)^2/(114/100))*S_pc +(fInt (1-y) m1+fInt L2 m+pnc3Sum m)≤1/2:=by
   have hy_sq:y^2≤((y_hi':ℝ)/(DD:ℝ))^2:=pow_le_pow_left₀ hy0_nn hy_up' 2
   have hterm:((43/100*y)^2/(114/100))*S_pc ≤(1849*(S_num:ℝ)*(y_hi':ℝ)*(y_hi':ℝ))/(2280000*(DD2:ℝ)):=by
    rw[hS_eq,hD2eq];have hS_nn':(0:ℝ)≤(S_num:ℝ):=Nat.cast_nonneg _
    have heq:((43/100*((y_hi':ℝ)/(DD:ℝ)))^2/(114/100))*((S_num:ℝ)/200) =(1849*(S_num:ℝ)*(y_hi':ℝ)*(y_hi':ℝ))/(2280000*(DD:ℝ)^2):=by field_simp;ring
    have hle:((43/100*y)^2/(114/100))*((S_num:ℝ)/200) ≤((43/100*((y_hi':ℝ)/(DD:ℝ)))^2/(114/100))*((S_num:ℝ)/200):=by
     have:(43/100*y)^2≤(43/100*((y_hi':ℝ)/(DD:ℝ)))^2:=by
      rw[mul_pow,mul_pow];exact Zp hy_sq (by norm_num)
     exact Zo (div_le_div_of_nonneg_right this (by norm_num)) (by positivity)
    linarith only[hle,heq]
   have hsum_le:((g4:ℝ)+(p2:ℝ)+(p3:ℝ))/(4*(DD2:ℝ)) +(1849*(S_num:ℝ)*(y_hi':ℝ)*(y_hi':ℝ))/(2280000*(DD2:ℝ))≤1/2:=by
    have hcomb:((g4:ℝ)+(p2:ℝ)+(p3:ℝ))/(4*(DD2:ℝ)) +(1849*(S_num:ℝ)*(y_hi':ℝ)*(y_hi':ℝ))/(2280000*(DD2:ℝ)) =(570000*((g4:ℝ)+(p2:ℝ)+(p3:ℝ))+1849*(S_num:ℝ)*(y_hi':ℝ)*(y_hi':ℝ)) /(2280000*(DD2:ℝ)):=by field_simp;ring
    rw[hcomb,div_le_div_iff₀ (by positivity) (by norm_num)];linarith only[h2a_nat]
   have hsplit:((g4:ℝ)+(p2:ℝ)+(p3:ℝ))/(4*(DD2:ℝ)) =(g4:ℝ)/(4*(DD2:ℝ))+(p2:ℝ)/(4*(DD2:ℝ))+(p3:ℝ)/(4*(DD2:ℝ)):=by ring
   linarith only[hg4_bd,hp2_bd,hp3_bd,hterm,hsum_le,hsplit]
  have hqb:(m1-m1^2/2)+(y-y^2-(57/100)*m1+(57/200)*m1^2)*S_pc +(fInt (1-y) m1+fInt L2 m+pnc3Sum m)≤1/2:=by
   have hrew:(m1-m1^2/2)+(y-y^2-(57/100)*m1+(57/200)*m1^2)*S_pc =(1-(57/100)*S_pc)*(m1-m1^2/2)+S_pc*(y*(1-y)):=by ring
   have hcoef_nn:0≤1-(57/100)*S_pc:=by dsimp only[S_pc];cases mod2 <;> norm_num
   have h1:=Zp hhit_m1c hcoef_nn;have h2:=Zp hy1y_bd hS_nn
   have hcomb:(1-(57/100)*S_pc)*(((4*DD*m1c-2*m1c*m1c:Nat):ℝ)/(4*(DD2:ℝ))) +S_pc*((y1y:ℝ)/(DD2:ℝ))+(pnc:ℝ)/(4*(DD2:ℝ)) =((20000-57*(S_num:ℝ))*(((4*DD*m1c-2*m1c*m1c:Nat):ℝ)) +20000*(pnc:ℝ)+400*(S_num:ℝ)*(y1y:ℝ))/(80000*(DD2:ℝ)):=by rw[hS_eq];field_simp;ring
   have hle_half:((20000-57*(S_num:ℝ))*(((4*DD*m1c-2*m1c*m1c:Nat):ℝ)) +20000*(pnc:ℝ)+400*(S_num:ℝ)*(y1y:ℝ))/(80000*(DD2:ℝ))≤1/2:=by
    rw[div_le_div_iff₀ (by positivity) (by norm_num)];linarith only[h2b_nat]
   linarith only[hrew,h1,h2,hpnc_bd,hcomb,hle_half]
  have hmax:max ((43/100*y)^2/(114/100)) (y-y^2-(57/100)*m1+(57/200)*m1^2)*S_pc ≤1/2-(m1-m1^2/2)-(fInt (1-y) m1+fInt L2 m+pnc3Sum m):=by
   rw[max_mul_of_nonneg _ _ hS_nn]
   exact max_le (by linarith only[hqa]) (by linarith only[hqb])
  change (m1-m1^2/2) +max ((43/100*y)^2/(114/100)) (y-y^2-(57/100)*m1+(57/200)*m1^2)*S_pc +(fInt (1-y) m1+fInt L2 m+pnc3Sum m)≤1/2;linarith only[hmax]
 | 3 =>
  simp only[Bool.and_eq_true,decide_eq_true_eq] at hok;right;right;left
  have h1:200*(g4:ℝ)≤271*(DD2:ℝ):=by exact_mod_cast hok.1
  have h2:200*(4*(y1y:ℝ)+(p1:ℝ))≤271*(DD2:ℝ):=by exact_mod_cast hok.2
  have hb1:(m1-m1^2/2)+fInt (1-y) m1≤271/800:=by
   have:(g4:ℝ)/(4*(DD2:ℝ))≤271/800:=by
    rw[div_le_div_iff₀ (by positivity) (by norm_num)];linarith only[h1]
   linarith only[hg4_bd,this]
  have hb2:(y-y^2)+fInt (1-y) m1≤271/800:=by
   have heq:(y1y:ℝ)/(DD2:ℝ)+(p1:ℝ)/(4*(DD2:ℝ)) =(4*(y1y:ℝ)+(p1:ℝ))/(4*(DD2:ℝ)):=by ring
   have hdiv:(4*(y1y:ℝ)+(p1:ℝ))/(4*(DD2:ℝ))≤271/800:=by
    rw[div_le_div_iff₀ (by positivity) (by norm_num)];linarith only[h2]
   have hy_eq:y-y^2=y*(1-y):=by ring
   linarith only[hy_eq,hy1y_bd,hp1_bd,heq,hdiv]
  have hmax:max (m1-m1^2/2) (y-y^2)≤271/800-fInt (1-y) m1 :=max_le (by linarith only[hb1]) (by linarith only[hb2])
  linarith only[hmax]
 | 4 =>
  simp only[decide_eq_true_eq] at hok;right;right;right;left
  have hnat:200*(((4*DD*m_hi'-2*m_hi'*m_hi':Nat):ℝ)+(fInt4 L2_hi m_hi':ℝ) +(p1:ℝ)+(p3:ℝ))+4*(S_num:ℝ)*(y1y:ℝ)≤400*(DD2:ℝ):=by exact_mod_cast hok
  have hmf:(m-m^2/2)+fInt L2 m ≤(((4*DD*m_hi'-2*m_hi'*m_hi':Nat):ℝ)+(fInt4 L2_hi m_hi':ℝ))/(4*(DD2:ℝ)):=by
   have h1:fInt L2 m≤ fInt ((L2_hi:ℝ)/(DD:ℝ)) m:=Wf hL2_nn hL2_ub hm_nn
   have h2:=X0 (L:=(L2_hi:ℝ)/(DD:ℝ)) hm_up'
    ((div_le_one hD).mpr (by exact_mod_cast hm_hi'D))
    ((div_le_one hD).mpr (by exact_mod_cast hL2_hiD))
   rw[add_div,Vz m_hi' hm_hi'D,X8];linarith only[h1,h2]
  have hSy:S_pc*y*(1-y)≤(S_num:ℝ)*(y1y:ℝ)/(200*(DD2:ℝ)):=by
   have h1:=Zp hy1y_bd hS_nn
   have heq:S_pc*(y*(1-y))=S_pc*y*(1-y):=by ring
   have heq2:S_pc*((y1y:ℝ)/(DD2:ℝ))=(S_num:ℝ)*(y1y:ℝ)/(200*(DD2:ℝ)):=by rw[hS_eq];ring
   linarith only[h1,heq,heq2]
  have hcomb:(((4*DD*m_hi'-2*m_hi'*m_hi':Nat):ℝ)+(fInt4 L2_hi m_hi':ℝ))/(4*(DD2:ℝ)) +(p1:ℝ)/(4*(DD2:ℝ))+(p3:ℝ)/(4*(DD2:ℝ))+(S_num:ℝ)*(y1y:ℝ)/(200*(DD2:ℝ)) =(200*(((4*DD*m_hi'-2*m_hi'*m_hi':Nat):ℝ)+(fInt4 L2_hi m_hi':ℝ) +(p1:ℝ)+(p3:ℝ))+4*(S_num:ℝ)*(y1y:ℝ))/(800*(DD2:ℝ)):=by field_simp;ring
  have hdiv:(200*(((4*DD*m_hi'-2*m_hi'*m_hi':Nat):ℝ)+(fInt4 L2_hi m_hi':ℝ) +(p1:ℝ)+(p3:ℝ))+4*(S_num:ℝ)*(y1y:ℝ))/(800*(DD2:ℝ))≤1/2:=by
   rw[div_le_div_iff₀ (by positivity) (by norm_num)];linarith only[hnat]
  change (m-m^2/2)+S_pc*y*(1-y)+(fInt (1-y) m1+fInt L2 m+pnc3Sum m)≤1/2;linarith only[hmf,hp1_bd,hp3_bd,hSy,hcomb,hdiv]
 | 5 =>
  simp only[decide_eq_true_eq] at hok;right;right;right;right;left
  have hS200:200≤ S_num:=by dsimp only[S_num];cases mod2 <;> norm_num
  have hnat:200*(((DD2+2*DD*m_hi'-m_hi'*m_hi':Nat):ℝ)+(pnc:ℝ)) +4*((S_num:ℝ)-200)*(y1y:ℝ)≤400*(DD2:ℝ):=by
   have h0:((200*(DD2+2*DD*m_hi'-m_hi'*m_hi'+pnc)+4*(S_num-200)*y1y:Nat):ℝ) ≤((400*DD2:Nat):ℝ):=by exact_mod_cast hok
   rw[Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hS200] at h0;push_cast at h0;exact h0
  have hSy:(S_pc-1)*y*(1-y)≤((S_num:ℝ)-200)*(y1y:ℝ)/(200*(DD2:ℝ)):=by
   have hS1_nn:0≤ S_pc-1:=by dsimp only[S_pc];cases mod2 <;> norm_num
   have h1:=Zp hy1y_bd hS1_nn
   have heq:(S_pc-1)*(y*(1-y))=(S_pc-1)*y*(1-y):=by ring
   have heq2:(S_pc-1)*((y1y:ℝ)/(DD2:ℝ))=((S_num:ℝ)-200)*(y1y:ℝ)/(200*(DD2:ℝ)):=by rw[hS_eq];ring
   linarith only[h1,heq,heq2]
  have hcomb:((DD2+2*DD*m_hi'-m_hi'*m_hi':Nat):ℝ)/(4*(DD2:ℝ)) +(pnc:ℝ)/(4*(DD2:ℝ))+((S_num:ℝ)-200)*(y1y:ℝ)/(200*(DD2:ℝ)) =(200*(((DD2+2*DD*m_hi'-m_hi'*m_hi':Nat):ℝ)+(pnc:ℝ)) +4*((S_num:ℝ)-200)*(y1y:ℝ))/(800*(DD2:ℝ)):=by field_simp;ring
  have hdiv:(200*(((DD2+2*DD*m_hi'-m_hi'*m_hi':Nat):ℝ)+(pnc:ℝ)) +4*((S_num:ℝ)-200)*(y1y:ℝ))/(800*(DD2:ℝ))≤1/2:=by
   rw[div_le_div_iff₀ (by positivity) (by norm_num)];linarith only[hnat]
  change (1+2*m-m^2)/4+(S_pc-1)*y*(1-y)+(fInt (1-y) m1+fInt L2 m+pnc3Sum m)≤1/2;linarith only[hamgm_mhi,hpnc_bd,hSy,hcomb,hdiv]
 | 6 =>
  simp only[decide_eq_true_eq] at hok;right;right;right;right;right;left;set cm:=min (DD2+2*DD*m_hi'-m_hi'*m_hi') (4*DD*m_hi'-2*m_hi'*m_hi'+4*y1y)
  have hnat:200*((cm:ℝ)+(p1:ℝ))≤271*(DD2:ℝ):=by exact_mod_cast hok
  have hmin_bd:min ((1+2*m-m^2)/4) ((m-m^2/2)+y*(1-y))≤(cm:ℝ)/(4*(DD2:ℝ)):=by
   dsimp only[cm]
   rw[Nat.cast_min,Wl (by positivity)]
   refine le_min ((Yp _ _).trans hamgm_mhi) ((Yq _ _).trans ?_)
   rw[Nat.cast_add,add_div]
   have heq:((4*y1y:Nat):ℝ)/(4*(DD2:ℝ))=(y1y:ℝ)/(DD2:ℝ):=by push_cast;ring
   linarith only[hhit_mhi,hy1y_bd,heq]
  have hdiv:((cm:ℝ)+(p1:ℝ))/(4*(DD2:ℝ))≤271/800:=by
   rw[div_le_div_iff₀ (by positivity) (by norm_num)];linarith only[hnat]
  have hsplit:((cm:ℝ)+(p1:ℝ))/(4*(DD2:ℝ))=(cm:ℝ)/(4*(DD2:ℝ))+(p1:ℝ)/(4*(DD2:ℝ)):=by ring
  linarith only[hmin_bd,hp1_bd,hdiv,hsplit]
 | 7 =>
  simp only[decide_eq_true_eq] at hok;right;right;right;right;right;right
  have hhelly:=Kj m1_0' y0 m1_hi' y_hi' (by omega) (by dsimp only[m1_0'];omega) hy_hi'D hm1_hi'D
   hm1_lo' hm1_up' hy_lo hy_up' hy1y_bd
  dsimp only at hhelly
  set c1:=if 2*m1_0'≤ DD-y0 then DD2-2*m1_0'*m1_0' else 0
  set c2:=if DD≤2*m1_0' then 2*(DD-m1_0')*(DD-m1_0') else 512265600
  set r3:=if DD≤2*y0+m1_0' then 0 else DD-2*y0-m1_0'
  set c3:=4*y1y+2*r3*r3;set c4:=max (max (c4Term m1_0' y0) (c4Term m1_0' y_hi')) (max (c4Term m1_hi' y0) (c4Term m1_hi' y_hi'))
  have hnat:200*(((4*DD*m_hi'-2*m_hi'*m_hi':Nat):ℝ) +((max (max c1 c2) (max c3 c4):Nat):ℝ))≤271*(DD2:ℝ):=by exact_mod_cast hok
  have hdiv:(((4*DD*m_hi'-2*m_hi'*m_hi':Nat):ℝ) +((max (max c1 c2) (max c3 c4):Nat):ℝ))/(4*(DD2:ℝ))≤271/800:=by
   rw[div_le_div_iff₀ (by positivity) (by norm_num)];linarith only[hnat]
  rw[add_div] at hdiv;linarith only[hhit_mhi,hhelly,hdiv]
 | 0=>simp at hok
 | _+8=>simp at hok
lemma Vd (mod2:Bool) (t:CTree) :∀ (m0 m1_0 y0 m_hi m1_hi y_hi:Nat),m_hi≤ DD->m1_hi≤ DD->y_hi≤ DD →
   midsLe t=true →
   checkTree mod2 m0 m1_0 y0 m_hi m1_hi y_hi t=true →
   ∀ {m m1 y:ℝ},(m0:ℝ)/(DD:ℝ)≤ m->m≤(m_hi:ℝ)/(DD:ℝ) →
    (m1_0:ℝ)/(DD:ℝ)≤ m1->m1≤(m1_hi:ℝ)/(DD:ℝ) →
    (y0:ℝ)/(DD:ℝ)≤ y->y≤(y_hi:ℝ)/(DD:ℝ) →
    m≤ m1->0≤ y->m1+y≤1 →
    CaseBBoundOK mod2 m m1 y:=by
 induction t with
 | L tag =>
  intro m0 m1_0 y0 m_hi m1_hi y_hi hm_hiD hm1_hiD hy_hiD _ hok m m1 y hm_lo hm_up hm1_lo hm1_up hy_lo hy_up hmm1 hy0 hsum
  exact Ke mod2 m0 m1_0 y0 m_hi m1_hi y_hi tag hm_hiD hm1_hiD hy_hiD hok
   hm_lo hm_up hm1_lo hm1_up hy_lo hy_up hmm1 hy0 hsum
 | N ax mid l r ihl ihr =>
  intro m0 m1_0 y0 m_hi m1_hi y_hi hm_hiD hm1_hiD hy_hiD hmids hok m m1 y hm_lo hm_up hm1_lo hm1_up hy_lo hy_up hmm1 hy0 hsum
  have hD:(0:ℝ)<(DD:ℝ):=by norm_num[DD]
  simp only[midsLe,Bool.and_eq_true,decide_eq_true_eq] at hmids;obtain⟨⟨hmidD,hml⟩,hmr⟩:=hmids;unfold checkTree at hok;dsimp only at hok;set m_hi':=min m_hi m1_hi;set m1_0':=max m1_0 m0;set m1_hi':=min m1_hi (DD-y0);set y_hi':=min y_hi (DD-m1_0');have hm_hi'D:m_hi'≤ DD:=(Yp _ _).trans hm_hiD;have hm1_hi'D:m1_hi'≤ DD:=(Yp _ _).trans hm1_hiD;have hy_hi'D:y_hi'≤ DD:=(Yp _ _).trans hy_hiD
  have hm10_y0:m1_0+y0≤ DD:=by
   have h1:((m1_0+y0:Nat):ℝ)/(DD:ℝ)≤1:=by rw[Nat.cast_add,add_div];linarith
   exact_mod_cast (div_le_one hD).mp h1
  have hm0_D:m0≤ DD:=by
   have:(m0:ℝ)/(DD:ℝ)≤1:=by linarith
   exact_mod_cast (div_le_one hD).mp this
  have hm_up':m≤(m_hi':ℝ)/(DD:ℝ):=by dsimp only[m_hi'];rw[Nat.cast_min,Wl hD.le];exact le_min hm_up (hmm1.trans hm1_up)
  have hm1_lo':(m1_0':ℝ)/(DD:ℝ)≤ m1:=by dsimp only[m1_0'];rw[Nat.cast_max,Q7 hD.le];exact max_le hm1_lo (hm_lo.trans hmm1)
  have hm1_up':m1≤(m1_hi':ℝ)/(DD:ℝ):=by
   dsimp only[m1_hi'];rw[Nat.cast_min,Wl hD.le]
   refine le_min hm1_up ?_;rw[Nat.cast_sub (by omega:y0≤ DD),sub_div,div_self hD.ne'];linarith
  have hy_up':y≤(y_hi':ℝ)/(DD:ℝ):=by
   dsimp only[y_hi'];rw[Nat.cast_min,Wl hD.le]
   refine le_min hy_up ?_;rw[Nat.cast_sub (by dsimp only[m1_0'];omega:m1_0'≤ DD),sub_div,div_self hD.ne'];linarith
  split_ifs at hok with hax0 hax1
  ·simp only[Bool.and_eq_true] at hok
   rcases le_total m ((mid:ℝ)/(DD:ℝ)) with hle|hge
   ·exact ihl m0 m1_0' y0 mid m1_hi' y_hi' hmidD hm1_hi'D hy_hi'D hml hok.1 hm_lo hle hm1_lo' hm1_up' hy_lo hy_up' hmm1 hy0 hsum
   ·exact ihr mid m1_0' y0 m_hi' m1_hi' y_hi' hm_hi'D hm1_hi'D hy_hi'D hmr hok.2 hge hm_up' hm1_lo' hm1_up' hy_lo hy_up' hmm1 hy0 hsum
  ·simp only[Bool.and_eq_true] at hok
   rcases le_total m1 ((mid:ℝ)/(DD:ℝ)) with hle|hge
   ·exact ihl m0 m1_0' y0 m_hi' mid y_hi' hm_hi'D hmidD hy_hi'D hml hok.1 hm_lo hm_up' hm1_lo' hle hy_lo hy_up' hmm1 hy0 hsum
   ·exact ihr m0 mid y0 m_hi' m1_hi' y_hi' hm_hi'D hm1_hi'D hy_hi'D hmr hok.2 hm_lo hm_up' hge hm1_up' hy_lo hy_up' hmm1 hy0 hsum
  ·simp only[Bool.and_eq_true] at hok
   rcases le_total y ((mid:ℝ)/(DD:ℝ)) with hle|hge
   ·exact ihl m0 m1_0' y0 m_hi' m1_hi' mid hm_hi'D hm1_hi'D hmidD hml hok.1 hm_lo hm_up' hm1_lo' hm1_up' hy_lo hle hmm1 hy0 hsum
   ·exact ihr m0 m1_0' mid m_hi' m1_hi' y_hi' hm_hi'D hm1_hi'D hy_hi'D hmr hok.2 hm_lo hm_up' hm1_lo' hm1_up' hge hy_up' hmm1 hy0 hsum
end CaseBCert

end Szabo272
