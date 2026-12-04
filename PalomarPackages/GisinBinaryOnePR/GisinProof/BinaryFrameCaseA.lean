module
public import GisinProof.BinaryFrameCore
@[expose] public section

namespace BinaryOnePR
set_option maxHeartbeats 9000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
private theorem rowA0 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,3,4) + w (6,5,6) + w (6,6,4) = 2 := h.triple (6,3,4) (6,5,6) (6,6,4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA1 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,5,6) + w (6,9,5) + w (9,4,5) = 2 := h.triple (5,5,6) (6,9,5) (9,4,5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA2 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,5,6) + w (5,6,5) + w (6,5,5) = 2 := h.triple (5,5,6) (5,6,5) (6,5,5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA3 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,9,5) + w (9,4,4) ≤ 2 := h.pair (6,9,5) (9,4,4) (by decide) (by decide) (by decide)
private theorem rowA4 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,6,4) + w (6,7,7) + w (9,4,4) = 2 := h.triple (5,6,4) (6,7,7) (9,4,4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA5 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,6,4) + w (5,6,6) + w (6,5,5) = 2 := h.triple (5,6,4) (5,6,6) (6,5,5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA6 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,7,7) + w (7,0,9) + w (7,5,4) = 2 := h.triple (6,7,7) (7,0,9) (7,5,4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA7 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,6,5) + w (6,5,7) + w (7,5,4) = 2 := h.triple (5,6,5) (6,5,7) (7,5,4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA8 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,6,3) + w (5,7,6) + w (6,5,5) = 2 := h.triple (5,6,3) (5,7,6) (6,5,5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA9 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,4,5) + w (6,6,4) + w (6,6,7) = 2 := h.triple (6,4,5) (6,6,4) (6,6,7) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA10 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,0,7) + w (6,6,7) + w (7,5,4) = 2 := h.triple (6,0,7) (6,6,7) (7,5,4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA11 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,6,6) + w (6,9,0) + w (8,3,4) = 2 := h.triple (6,6,6) (6,9,0) (8,3,4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA12 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,3,6) + w (6,5,4) + w (6,6,6) = 2 := h.triple (6,3,6) (6,5,4) (6,6,6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA13 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,3,0) + w (6,3,6) + w (7,6,5) = 2 := h.triple (6,3,0) (6,3,6) (7,6,5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA14 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,6,5) + w (6,5,4) + w (6,5,6) = 2 := h.triple (5,6,5) (6,5,4) (6,5,6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA15 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,3,4) + w (6,3,10) + w (7,6,5) = 2 := h.triple (6,3,4) (6,3,10) (7,6,5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA16 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,3,10) + w (10,5,4) ≤ 2 := h.pair (6,3,10) (10,5,4) (by decide) (by decide) (by decide)
private theorem rowA17 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,6,5) + w (6,5,10) + w (10,5,4) = 2 := h.triple (5,6,5) (6,5,10) (10,5,4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA18 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,5,10) + w (10,6,4) ≤ 2 := h.pair (6,5,10) (10,6,4) (by decide) (by decide) (by decide)
private theorem rowA19 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,6,6) + w (7,0,10) + w (10,6,4) = 2 := h.triple (5,6,6) (7,0,10) (10,6,4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA20 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (7,0,10) + w (10,5,3) ≤ 2 := h.pair (7,0,10) (10,5,3) (by decide) (by decide) (by decide)
private theorem rowA21 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,6,5) + w (7,5,10) + w (10,5,3) = 2 := h.triple (5,6,5) (7,5,10) (10,5,3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA22 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (7,5,10) + w (10,6,3) ≤ 2 := h.pair (7,5,10) (10,6,3) (by decide) (by decide) (by decide)
private theorem rowA23 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,7,6) + w (6,4,7) + w (10,6,3) = 2 := h.triple (5,7,6) (6,4,7) (10,6,3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA24 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,4,7) + w (6,10,7) + w (7,5,4) = 2 := h.triple (6,4,7) (6,10,7) (7,5,4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA25 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,9,0) + w (9,4,5) ≤ 2 := h.pair (6,9,0) (9,4,5) (by decide) (by decide) (by decide)
private theorem rowA26 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,7,4) + w (7,6,9) + w (8,3,4) = 2 := h.triple (6,7,4) (7,6,9) (8,3,4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA27 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,4,4) + w (6,5,6) + w (6,7,4) = 2 := h.triple (6,4,4) (6,5,6) (6,7,4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA28 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,4,4) + w (6,4,7) + w (6,6,5) = 2 := h.triple (6,4,4) (6,4,7) (6,6,5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA29 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,5,6) + w (6,4,5) + w (6,6,5) = 2 := h.triple (5,5,6) (6,4,5) (6,6,5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA30 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (7,5,4) + w (7,6,9) ≤ 2 := h.pair (7,5,4) (7,6,9) (by decide) (by decide) (by decide)
private theorem rowA31 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,5,6) + w (6,3,5) + w (7,6,5) = 2 := h.triple (5,5,6) (6,3,5) (7,6,5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA32 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,3,5) + w (7,6,4) + w (7,6,10) = 2 := h.triple (6,3,5) (7,6,4) (7,6,10) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA33 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,6,6) + w (6,4,6) + w (7,6,4) = 2 := h.triple (5,6,6) (6,4,6) (7,6,4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA34 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,4,6) + w (6,5,4) + w (6,7,6) = 2 := h.triple (6,4,6) (6,5,4) (6,7,6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA35 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,5,7) + w (7,0,4) + w (7,6,4) = 2 := h.triple (6,5,7) (7,0,4) (7,6,4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA36 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,4,5) + w (6,6,3) + w (6,6,6) = 2 := h.triple (6,4,5) (6,6,3) (6,6,6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA37 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,6,4) + w (6,6,6) + w (7,4,4) = 2 := h.triple (5,6,4) (6,6,6) (7,4,4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA38 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,5,7) + w (7,4,4) + w (7,10,4) = 2 := h.triple (6,5,7) (7,4,4) (7,10,4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA39 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,3,5) + w (7,6,0) + w (7,6,6) = 2 := h.triple (6,3,5) (7,6,0) (7,6,6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA40 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,6,4) + w (6,4,4) + w (7,6,6) = 2 := h.triple (5,6,4) (6,4,4) (7,6,6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA41 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,10,7) + w (10,4,5) ≤ 2 := h.pair (6,10,7) (10,4,5) (by decide) (by decide) (by decide)
private theorem rowA42 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,5,6) + w (6,10,5) + w (10,4,5) = 2 := h.triple (5,5,6) (6,10,5) (10,4,5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA43 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,10,5) + w (10,4,7) ≤ 2 := h.pair (6,10,5) (10,4,7) (by decide) (by decide) (by decide)
private theorem rowA44 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,7,6) + w (6,6,3) + w (10,4,7) = 2 := h.triple (5,7,6) (6,6,3) (10,4,7) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA45 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,3,8) + w (6,7,6) + w (9,4,3) = 2 := h.triple (6,3,8) (6,7,6) (9,4,3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowA46 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,3,8) + w (7,6,5) ≤ 2 := h.pair (6,3,8) (7,6,5) (by decide) (by decide) (by decide)
private theorem rowA47 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,5,7) + w (9,4,3) ≤ 2 := h.pair (6,5,7) (9,4,3) (by decide) (by decide) (by decide)

theorem no_frame_caseA (w : Ray3 → ℤ) (h : FrameLaws w)
    (p114 : w (6,5,5) = 2)
    : False := by
  have b115 : 2 ≤ w (6,5,5) := le_of_eq p114.symm
  have b117 : w (5,5,6) ≤ 0 :=
    le_triple_0 (w (5,5,6)) (w (5,6,5)) (w (6,5,5)) 0 2 (rowA2 w h) ((h.bound (5,6,5) (by decide)).1) (b115)
  have b118 : w (5,6,5) ≤ 0 :=
    le_triple_1 (w (5,5,6)) (w (5,6,5)) (w (6,5,5)) 0 2 (rowA2 w h) ((h.bound (5,5,6) (by decide)).1) (b115)
  have b119 : w (5,6,4) ≤ 0 :=
    le_triple_0 (w (5,6,4)) (w (5,6,6)) (w (6,5,5)) 0 2 (rowA5 w h) ((h.bound (5,6,6) (by decide)).1) (b115)
  have b120 : w (5,6,6) ≤ 0 :=
    le_triple_1 (w (5,6,4)) (w (5,6,6)) (w (6,5,5)) 0 2 (rowA5 w h) ((h.bound (5,6,4) (by decide)).1) (b115)
  have b122 : w (5,7,6) ≤ 0 :=
    le_triple_1 (w (5,6,3)) (w (5,7,6)) (w (6,5,5)) 0 2 (rowA8 w h) ((h.bound (5,6,3) (by decide)).1) (b115)
  rcases split02 (w (7,5,4)) ((h.bound (7,5,4) (by decide)).1) ((h.bound (7,5,4) (by decide)).2) with p123 | p166 | p298
  ·
    have b125 : w (7,5,4) ≤ 0 := le_of_eq p123
    have b126 : 2 ≤ w (6,5,7) :=
      ge_triple_1 (w (5,6,5)) (w (6,5,7)) (w (7,5,4)) 0 0 (rowA7 w h) (b118) (b125)
    have b128 : w (7,6,4) ≤ 0 :=
      le_triple_2 (w (6,5,7)) (w (7,0,4)) (w (7,6,4)) 2 0 (rowA35 w h) (b126) ((h.bound (7,0,4) (by decide)).1)
    have b131 : w (9,4,3) ≤ 0 :=
      le_pair_1 (w (6,5,7)) (w (9,4,3)) 2 (rowA47 w h) (b126)
    have b132 : 2 ≤ w (6,4,6) :=
      ge_triple_1 (w (5,6,6)) (w (6,4,6)) (w (7,6,4)) 0 0 (rowA33 w h) (b120) (b128)
    have b134 : w (6,5,4) ≤ 0 :=
      le_triple_1 (w (6,4,6)) (w (6,5,4)) (w (6,7,6)) 2 0 (rowA34 w h) (b132) ((h.bound (6,7,6) (by decide)).1)
    have b135 : w (6,7,6) ≤ 0 :=
      le_triple_2 (w (6,4,6)) (w (6,5,4)) (w (6,7,6)) 2 0 (rowA34 w h) (b132) ((h.bound (6,5,4) (by decide)).1)
    have b141 : 2 ≤ w (6,5,6) :=
      ge_triple_2 (w (5,6,5)) (w (6,5,4)) (w (6,5,6)) 0 0 (rowA14 w h) (b118) (b134)
    have b142 : 2 ≤ w (6,3,8) :=
      ge_triple_0 (w (6,3,8)) (w (6,7,6)) (w (9,4,3)) 0 0 (rowA45 w h) (b135) (b131)
    have b147 : w (6,4,4) ≤ 0 :=
      le_triple_0 (w (6,4,4)) (w (6,5,6)) (w (6,7,4)) 2 0 (rowA27 w h) (b141) ((h.bound (6,7,4) (by decide)).1)
    have b149 : w (7,6,5) ≤ 0 :=
      le_pair_1 (w (6,3,8)) (w (7,6,5)) 2 (rowA46 w h) (b142)
    have b154 : 2 ≤ w (7,6,6) :=
      ge_triple_2 (w (5,6,4)) (w (6,4,4)) (w (7,6,6)) 0 0 (rowA40 w h) (b119) (b147)
    have b157 : 2 ≤ w (6,3,5) :=
      ge_triple_1 (w (5,5,6)) (w (6,3,5)) (w (7,6,5)) 0 0 (rowA31 w h) (b117) (b149)
    have b163 : w (6,3,5) ≤ 0 :=
      le_triple_0 (w (6,3,5)) (w (7,6,0)) (w (7,6,6)) 0 2 (rowA39 w h) ((h.bound (7,6,0) (by decide)).1) (b154)
    exact bounds_conflict (w (6,3,5)) 2 0 (b157) (b163) (by decide)
  ·
    have b167 : 1 ≤ w (7,5,4) := le_of_eq p166.symm
    have b168 : w (7,5,4) ≤ 1 := le_of_eq p166
    have b172 : 1 ≤ w (6,5,7) :=
      ge_triple_1 (w (5,6,5)) (w (6,5,7)) (w (7,5,4)) 0 1 (rowA7 w h) (b118) (b168)
    have b177 : w (7,6,9) ≤ 1 :=
      le_pair_1 (w (7,5,4)) (w (7,6,9)) 1 (rowA30 w h) (b167)
    have b180 : w (7,6,4) ≤ 1 :=
      le_triple_2 (w (6,5,7)) (w (7,0,4)) (w (7,6,4)) 1 0 (rowA35 w h) (b172) ((h.bound (7,0,4) (by decide)).1)
    have b181 : w (7,4,4) ≤ 1 :=
      le_triple_1 (w (6,5,7)) (w (7,4,4)) (w (7,10,4)) 1 0 (rowA38 w h) (b172) ((h.bound (7,10,4) (by decide)).1)
    have b183 : w (9,4,3) ≤ 1 :=
      le_pair_1 (w (6,5,7)) (w (9,4,3)) 1 (rowA47 w h) (b172)
    have b186 : 1 ≤ w (6,4,6) :=
      ge_triple_1 (w (5,6,6)) (w (6,4,6)) (w (7,6,4)) 0 1 (rowA33 w h) (b120) (b180)
    have b187 : 1 ≤ w (6,6,6) :=
      ge_triple_1 (w (5,6,4)) (w (6,6,6)) (w (7,4,4)) 0 1 (rowA37 w h) (b119) (b181)
    have b190 : w (6,5,4) ≤ 1 :=
      le_triple_1 (w (6,4,6)) (w (6,5,4)) (w (6,7,6)) 1 0 (rowA34 w h) (b186) ((h.bound (6,7,6) (by decide)).1)
    have b195 : w (6,4,5) ≤ 1 :=
      le_triple_0 (w (6,4,5)) (w (6,6,3)) (w (6,6,6)) 0 1 (rowA36 w h) ((h.bound (6,6,3) (by decide)).1) (b187)
    have b198 : 1 ≤ w (6,5,6) :=
      ge_triple_2 (w (5,6,5)) (w (6,5,4)) (w (6,5,6)) 0 1 (rowA14 w h) (b118) (b190)
    have b199 : 1 ≤ w (6,6,5) :=
      ge_triple_2 (w (5,5,6)) (w (6,4,5)) (w (6,6,5)) 0 1 (rowA29 w h) (b117) (b195)
    have b204 : w (6,4,4) ≤ 1 :=
      le_triple_0 (w (6,4,4)) (w (6,5,6)) (w (6,7,4)) 1 0 (rowA27 w h) (b198) ((h.bound (6,7,4) (by decide)).1)
    have b208 : 1 ≤ w (7,6,6) :=
      ge_triple_2 (w (5,6,4)) (w (6,4,4)) (w (7,6,6)) 0 1 (rowA40 w h) (b119) (b204)
    have b211 : w (6,3,5) ≤ 1 :=
      le_triple_0 (w (6,3,5)) (w (7,6,0)) (w (7,6,6)) 0 1 (rowA39 w h) ((h.bound (7,6,0) (by decide)).1) (b208)
    have b214 : 1 ≤ w (7,6,5) :=
      ge_triple_2 (w (5,5,6)) (w (6,3,5)) (w (7,6,5)) 0 1 (rowA31 w h) (b117) (b211)
    rcases split12 (w (6,6,6)) (b187) ((h.bound (6,6,6) (by decide)).2) with p218 | p277
    ·
      have b219 : 1 ≤ w (6,6,6) := le_of_eq p218.symm
      have b220 : w (6,6,6) ≤ 1 := le_of_eq p218
      rcases split12 (w (7,6,5)) (b214) ((h.bound (7,6,5) (by decide)).2) with p223 | p260
      ·
        have b225 : w (7,6,5) ≤ 1 := le_of_eq p223
        have b226 : 1 ≤ w (6,3,5) :=
          ge_triple_1 (w (5,5,6)) (w (6,3,5)) (w (7,6,5)) 0 1 (rowA31 w h) (b117) (b225)
        have b229 : w (7,6,6) ≤ 1 :=
          le_triple_2 (w (6,3,5)) (w (7,6,0)) (w (7,6,6)) 1 0 (rowA39 w h) (b226) ((h.bound (7,6,0) (by decide)).1)
        have b230 : 1 ≤ w (6,4,4) :=
          ge_triple_1 (w (5,6,4)) (w (6,4,4)) (w (7,6,6)) 0 1 (rowA40 w h) (b119) (b229)
        have b233 : w (6,4,7) ≤ 0 :=
          le_triple_1 (w (6,4,4)) (w (6,4,7)) (w (6,6,5)) 1 1 (rowA28 w h) (b230) (b199)
        have b234 : w (6,6,5) ≤ 1 :=
          le_triple_2 (w (6,4,4)) (w (6,4,7)) (w (6,6,5)) 1 0 (rowA28 w h) (b230) ((h.bound (6,4,7) (by decide)).1)
        have b239 : 1 ≤ w (6,10,7) :=
          ge_triple_1 (w (6,4,7)) (w (6,10,7)) (w (7,5,4)) 0 1 (rowA24 w h) (b233) (b168)
        have b240 : 1 ≤ w (6,4,5) :=
          ge_triple_1 (w (5,5,6)) (w (6,4,5)) (w (6,6,5)) 0 1 (rowA29 w h) (b117) (b234)
        have b246 : w (10,4,5) ≤ 1 :=
          le_pair_1 (w (6,10,7)) (w (10,4,5)) 1 (rowA41 w h) (b239)
        have b247 : w (6,6,3) ≤ 0 :=
          le_triple_1 (w (6,4,5)) (w (6,6,3)) (w (6,6,6)) 1 1 (rowA36 w h) (b240) (b219)
        have b253 : 1 ≤ w (6,10,5) :=
          ge_triple_1 (w (5,5,6)) (w (6,10,5)) (w (10,4,5)) 0 1 (rowA42 w h) (b117) (b246)
        have b254 : 2 ≤ w (10,4,7) :=
          ge_triple_2 (w (5,7,6)) (w (6,6,3)) (w (10,4,7)) 0 0 (rowA44 w h) (b122) (b247)
        have b258 : w (6,10,5) ≤ 0 :=
          le_pair_0 (w (6,10,5)) (w (10,4,7)) 2 (rowA43 w h) (b254)
        exact bounds_conflict (w (6,10,5)) 1 0 (b253) (b258) (by decide)
      ·
        have b261 : 2 ≤ w (7,6,5) := le_of_eq p260.symm
        have b264 : w (6,3,6) ≤ 0 :=
          le_triple_1 (w (6,3,0)) (w (6,3,6)) (w (7,6,5)) 0 2 (rowA13 w h) ((h.bound (6,3,0) (by decide)).1) (b261)
        have b268 : w (6,3,8) ≤ 0 :=
          le_pair_0 (w (6,3,8)) (w (7,6,5)) 2 (rowA46 w h) (b261)
        have b269 : 1 ≤ w (6,5,4) :=
          ge_triple_1 (w (6,3,6)) (w (6,5,4)) (w (6,6,6)) 0 1 (rowA12 w h) (b264) (b220)
        have b271 : 1 ≤ w (6,7,6) :=
          ge_triple_1 (w (6,3,8)) (w (6,7,6)) (w (9,4,3)) 0 1 (rowA45 w h) (b268) (b183)
        have b274 : w (6,4,6) ≤ 0 :=
          le_triple_0 (w (6,4,6)) (w (6,5,4)) (w (6,7,6)) 1 1 (rowA34 w h) (b269) (b271)
        exact bounds_conflict (w (6,4,6)) 1 0 (b186) (b274) (by decide)
    ·
      have b278 : 2 ≤ w (6,6,6) := le_of_eq p277.symm
      have b281 : w (8,3,4) ≤ 0 :=
        le_triple_2 (w (6,6,6)) (w (6,9,0)) (w (8,3,4)) 2 0 (rowA11 w h) (b278) ((h.bound (6,9,0) (by decide)).1)
      have b283 : w (6,5,4) ≤ 0 :=
        le_triple_1 (w (6,3,6)) (w (6,5,4)) (w (6,6,6)) 0 2 (rowA12 w h) ((h.bound (6,3,6) (by decide)).1) (b278)
      have b287 : 1 ≤ w (6,7,4) :=
        ge_triple_0 (w (6,7,4)) (w (7,6,9)) (w (8,3,4)) 1 0 (rowA26 w h) (b177) (b281)
      have b289 : 2 ≤ w (6,5,6) :=
        ge_triple_2 (w (5,6,5)) (w (6,5,4)) (w (6,5,6)) 0 0 (rowA14 w h) (b118) (b283)
      have b295 : w (6,4,4) ≤ (-1) :=
        le_triple_0 (w (6,4,4)) (w (6,5,6)) (w (6,7,4)) 2 1 (rowA27 w h) (b289) (b287)
      exact bounds_conflict (w (6,4,4)) 0 (-1) ((h.bound (6,4,4) (by decide)).1) (b295) (by decide)
  ·
    have b299 : 2 ≤ w (7,5,4) := le_of_eq p298.symm
    have b301 : w (6,7,7) ≤ 0 :=
      le_triple_0 (w (6,7,7)) (w (7,0,9)) (w (7,5,4)) 0 2 (rowA6 w h) ((h.bound (7,0,9) (by decide)).1) (b299)
    have b305 : w (6,6,7) ≤ 0 :=
      le_triple_1 (w (6,0,7)) (w (6,6,7)) (w (7,5,4)) 0 2 (rowA10 w h) ((h.bound (6,0,7) (by decide)).1) (b299)
    have b306 : w (6,4,7) ≤ 0 :=
      le_triple_0 (w (6,4,7)) (w (6,10,7)) (w (7,5,4)) 0 2 (rowA24 w h) ((h.bound (6,10,7) (by decide)).1) (b299)
    have b308 : w (7,6,9) ≤ 0 :=
      le_pair_1 (w (7,5,4)) (w (7,6,9)) 2 (rowA30 w h) (b299)
    have b309 : 2 ≤ w (9,4,4) :=
      ge_triple_2 (w (5,6,4)) (w (6,7,7)) (w (9,4,4)) 0 0 (rowA4 w h) (b119) (b301)
    have b310 : 2 ≤ w (10,6,3) :=
      ge_triple_2 (w (5,7,6)) (w (6,4,7)) (w (10,6,3)) 0 0 (rowA23 w h) (b122) (b306)
    have b311 : w (6,9,5) ≤ 0 :=
      le_pair_0 (w (6,9,5)) (w (9,4,4)) 2 (rowA3 w h) (b309)
    have b312 : w (7,5,10) ≤ 0 :=
      le_pair_0 (w (7,5,10)) (w (10,6,3)) 2 (rowA22 w h) (b310)
    have b313 : 2 ≤ w (9,4,5) :=
      ge_triple_2 (w (5,5,6)) (w (6,9,5)) (w (9,4,5)) 0 0 (rowA1 w h) (b117) (b311)
    have b314 : 2 ≤ w (10,5,3) :=
      ge_triple_2 (w (5,6,5)) (w (7,5,10)) (w (10,5,3)) 0 0 (rowA21 w h) (b118) (b312)
    have b315 : w (6,9,0) ≤ 0 :=
      le_pair_0 (w (6,9,0)) (w (9,4,5)) 2 (rowA25 w h) (b313)
    have b316 : w (7,0,10) ≤ 0 :=
      le_pair_0 (w (7,0,10)) (w (10,5,3)) 2 (rowA20 w h) (b314)
    have b317 : 2 ≤ w (10,6,4) :=
      ge_triple_2 (w (5,6,6)) (w (7,0,10)) (w (10,6,4)) 0 0 (rowA19 w h) (b120) (b316)
    have b318 : w (6,5,10) ≤ 0 :=
      le_pair_0 (w (6,5,10)) (w (10,6,4)) 2 (rowA18 w h) (b317)
    have b319 : 2 ≤ w (10,5,4) :=
      ge_triple_2 (w (5,6,5)) (w (6,5,10)) (w (10,5,4)) 0 0 (rowA17 w h) (b118) (b318)
    have b320 : w (6,3,10) ≤ 0 :=
      le_pair_0 (w (6,3,10)) (w (10,5,4)) 2 (rowA16 w h) (b319)
    rcases split02 (w (6,6,6)) ((h.bound (6,6,6) (by decide)).1) ((h.bound (6,6,6) (by decide)).2) with p321 | p417 | p446
    ·
      have b323 : w (6,6,6) ≤ 0 := le_of_eq p321
      have b324 : 2 ≤ w (8,3,4) :=
        ge_triple_2 (w (6,6,6)) (w (6,9,0)) (w (8,3,4)) 0 0 (rowA11 w h) (b323) (b315)
      have b326 : w (6,7,4) ≤ 0 :=
        le_triple_0 (w (6,7,4)) (w (7,6,9)) (w (8,3,4)) 0 2 (rowA26 w h) ((h.bound (7,6,9) (by decide)).1) (b324)
      rcases split02 (w (7,6,5)) ((h.bound (7,6,5) (by decide)).1) ((h.bound (7,6,5) (by decide)).2) with p328 | p348 | p393
      ·
        have b330 : w (7,6,5) ≤ 0 := le_of_eq p328
        have b331 : 2 ≤ w (6,3,4) :=
          ge_triple_0 (w (6,3,4)) (w (6,3,10)) (w (7,6,5)) 0 0 (rowA15 w h) (b320) (b330)
        have b332 : 2 ≤ w (6,3,5) :=
          ge_triple_1 (w (5,5,6)) (w (6,3,5)) (w (7,6,5)) 0 0 (rowA31 w h) (b117) (b330)
        have b333 : w (6,5,6) ≤ 0 :=
          le_triple_1 (w (6,3,4)) (w (6,5,6)) (w (6,6,4)) 2 0 (rowA0 w h) (b331) ((h.bound (6,6,4) (by decide)).1)
        have b335 : w (7,6,4) ≤ 0 :=
          le_triple_1 (w (6,3,5)) (w (7,6,4)) (w (7,6,10)) 2 0 (rowA32 w h) (b332) ((h.bound (7,6,10) (by decide)).1)
        have b339 : 2 ≤ w (6,5,4) :=
          ge_triple_1 (w (5,6,5)) (w (6,5,4)) (w (6,5,6)) 0 0 (rowA14 w h) (b118) (b333)
        have b342 : 2 ≤ w (6,4,6) :=
          ge_triple_1 (w (5,6,6)) (w (6,4,6)) (w (7,6,4)) 0 0 (rowA33 w h) (b120) (b335)
        have b345 : w (6,4,6) ≤ 0 :=
          le_triple_0 (w (6,4,6)) (w (6,5,4)) (w (6,7,6)) 2 0 (rowA34 w h) (b339) ((h.bound (6,7,6) (by decide)).1)
        exact bounds_conflict (w (6,4,6)) 2 0 (b342) (b345) (by decide)
      ·
        have b350 : w (7,6,5) ≤ 1 := le_of_eq p348
        have b354 : 1 ≤ w (6,3,4) :=
          ge_triple_0 (w (6,3,4)) (w (6,3,10)) (w (7,6,5)) 0 1 (rowA15 w h) (b320) (b350)
        have b356 : 1 ≤ w (6,3,5) :=
          ge_triple_1 (w (5,5,6)) (w (6,3,5)) (w (7,6,5)) 0 1 (rowA31 w h) (b117) (b350)
        have b361 : w (7,6,4) ≤ 1 :=
          le_triple_1 (w (6,3,5)) (w (7,6,4)) (w (7,6,10)) 1 0 (rowA32 w h) (b356) ((h.bound (7,6,10) (by decide)).1)
        have b369 : 1 ≤ w (6,4,6) :=
          ge_triple_1 (w (5,6,6)) (w (6,4,6)) (w (7,6,4)) 0 1 (rowA33 w h) (b120) (b361)
        have b373 : w (6,5,4) ≤ 1 :=
          le_triple_1 (w (6,4,6)) (w (6,5,4)) (w (6,7,6)) 1 0 (rowA34 w h) (b369) ((h.bound (6,7,6) (by decide)).1)
        have b380 : 1 ≤ w (6,5,6) :=
          ge_triple_2 (w (5,6,5)) (w (6,5,4)) (w (6,5,6)) 0 1 (rowA14 w h) (b118) (b373)
        have b383 : w (6,6,4) ≤ 0 :=
          le_triple_2 (w (6,3,4)) (w (6,5,6)) (w (6,6,4)) 1 1 (rowA0 w h) (b354) (b380)
        have b384 : w (6,4,4) ≤ 1 :=
          le_triple_0 (w (6,4,4)) (w (6,5,6)) (w (6,7,4)) 1 0 (rowA27 w h) (b380) ((h.bound (6,7,4) (by decide)).1)
        have b386 : 2 ≤ w (6,4,5) :=
          ge_triple_0 (w (6,4,5)) (w (6,6,4)) (w (6,6,7)) 0 0 (rowA9 w h) (b383) (b305)
        have b387 : 1 ≤ w (6,6,5) :=
          ge_triple_2 (w (6,4,4)) (w (6,4,7)) (w (6,6,5)) 1 0 (rowA28 w h) (b384) (b306)
        have b390 : w (5,5,6) ≤ (-1) :=
          le_triple_0 (w (5,5,6)) (w (6,4,5)) (w (6,6,5)) 2 1 (rowA29 w h) (b386) (b387)
        exact bounds_conflict (w (5,5,6)) 0 (-1) ((h.bound (5,5,6) (by decide)).1) (b390) (by decide)
      ·
        have b394 : 2 ≤ w (7,6,5) := le_of_eq p393.symm
        have b397 : w (6,3,6) ≤ 0 :=
          le_triple_1 (w (6,3,0)) (w (6,3,6)) (w (7,6,5)) 0 2 (rowA13 w h) ((h.bound (6,3,0) (by decide)).1) (b394)
        have b398 : w (6,3,4) ≤ 0 :=
          le_triple_0 (w (6,3,4)) (w (6,3,10)) (w (7,6,5)) 0 2 (rowA15 w h) ((h.bound (6,3,10) (by decide)).1) (b394)
        have b401 : 2 ≤ w (6,5,4) :=
          ge_triple_1 (w (6,3,6)) (w (6,5,4)) (w (6,6,6)) 0 0 (rowA12 w h) (b397) (b323)
        have b402 : w (6,5,6) ≤ 0 :=
          le_triple_2 (w (5,6,5)) (w (6,5,4)) (w (6,5,6)) 0 2 (rowA14 w h) ((h.bound (5,6,5) (by decide)).1) (b401)
        have b405 : 2 ≤ w (6,6,4) :=
          ge_triple_2 (w (6,3,4)) (w (6,5,6)) (w (6,6,4)) 0 0 (rowA0 w h) (b398) (b402)
        have b406 : 2 ≤ w (6,4,4) :=
          ge_triple_0 (w (6,4,4)) (w (6,5,6)) (w (6,7,4)) 0 0 (rowA27 w h) (b402) (b326)
        have b409 : w (6,4,5) ≤ 0 :=
          le_triple_0 (w (6,4,5)) (w (6,6,4)) (w (6,6,7)) 2 0 (rowA9 w h) (b405) ((h.bound (6,6,7) (by decide)).1)
        have b410 : w (6,6,5) ≤ 0 :=
          le_triple_2 (w (6,4,4)) (w (6,4,7)) (w (6,6,5)) 2 0 (rowA28 w h) (b406) ((h.bound (6,4,7) (by decide)).1)
        have b414 : 2 ≤ w (5,5,6) :=
          ge_triple_0 (w (5,5,6)) (w (6,4,5)) (w (6,6,5)) 0 0 (rowA29 w h) (b409) (b410)
        exact bounds_conflict (w (5,5,6)) 2 0 (b414) (b117) (by decide)
    ·
      have b418 : 1 ≤ w (6,6,6) := le_of_eq p417.symm
      have b420 : w (8,3,4) ≤ 1 :=
        le_triple_2 (w (6,6,6)) (w (6,9,0)) (w (8,3,4)) 1 0 (rowA11 w h) (b418) ((h.bound (6,9,0) (by decide)).1)
      have b423 : w (6,5,4) ≤ 1 :=
        le_triple_1 (w (6,3,6)) (w (6,5,4)) (w (6,6,6)) 0 1 (rowA12 w h) ((h.bound (6,3,6) (by decide)).1) (b418)
      have b429 : 1 ≤ w (6,7,4) :=
        ge_triple_0 (w (6,7,4)) (w (7,6,9)) (w (8,3,4)) 0 1 (rowA26 w h) (b308) (b420)
      have b430 : 1 ≤ w (6,5,6) :=
        ge_triple_2 (w (5,6,5)) (w (6,5,4)) (w (6,5,6)) 0 1 (rowA14 w h) (b118) (b423)
      have b436 : w (6,4,4) ≤ 0 :=
        le_triple_0 (w (6,4,4)) (w (6,5,6)) (w (6,7,4)) 1 1 (rowA27 w h) (b430) (b429)
      have b439 : w (6,6,4) ≤ 1 :=
        le_triple_2 (w (6,3,4)) (w (6,5,6)) (w (6,6,4)) 0 1 (rowA0 w h) ((h.bound (6,3,4) (by decide)).1) (b430)
      have b441 : 1 ≤ w (6,4,5) :=
        ge_triple_0 (w (6,4,5)) (w (6,6,4)) (w (6,6,7)) 1 0 (rowA9 w h) (b439) (b305)
      have b442 : 2 ≤ w (6,6,5) :=
        ge_triple_2 (w (6,4,4)) (w (6,4,7)) (w (6,6,5)) 0 0 (rowA28 w h) (b436) (b306)
      have b443 : w (5,5,6) ≤ (-1) :=
        le_triple_0 (w (5,5,6)) (w (6,4,5)) (w (6,6,5)) 1 2 (rowA29 w h) (b441) (b442)
      exact bounds_conflict (w (5,5,6)) 0 (-1) ((h.bound (5,5,6) (by decide)).1) (b443) (by decide)
    ·
      have b447 : 2 ≤ w (6,6,6) := le_of_eq p446.symm
      have b449 : w (8,3,4) ≤ 0 :=
        le_triple_2 (w (6,6,6)) (w (6,9,0)) (w (8,3,4)) 2 0 (rowA11 w h) (b447) ((h.bound (6,9,0) (by decide)).1)
      have b451 : w (6,5,4) ≤ 0 :=
        le_triple_1 (w (6,3,6)) (w (6,5,4)) (w (6,6,6)) 0 2 (rowA12 w h) ((h.bound (6,3,6) (by decide)).1) (b447)
      have b455 : 2 ≤ w (6,7,4) :=
        ge_triple_0 (w (6,7,4)) (w (7,6,9)) (w (8,3,4)) 0 0 (rowA26 w h) (b308) (b449)
      have b456 : 2 ≤ w (6,5,6) :=
        ge_triple_2 (w (5,6,5)) (w (6,5,4)) (w (6,5,6)) 0 0 (rowA14 w h) (b118) (b451)
      have b461 : w (6,4,4) ≤ (-2) :=
        le_triple_0 (w (6,4,4)) (w (6,5,6)) (w (6,7,4)) 2 2 (rowA27 w h) (b456) (b455)
      exact bounds_conflict (w (6,4,4)) 0 (-2) ((h.bound (6,4,4) (by decide)).1) (b461) (by decide)

#print axioms no_frame_caseA
end BinaryOnePR
