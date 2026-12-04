module
public import GisinProof.BinaryFrameCore
@[expose] public section

namespace BinaryOnePR
set_option maxHeartbeats 9000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
private theorem rowB0 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,6,4) + w (5,6,6) + w (6,5,5) = 2 := h.triple (5,6,4) (5,6,6) (6,5,5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB1 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,6,5) + w (6,5,4) + w (6,5,6) = 2 := h.triple (5,6,5) (6,5,4) (6,5,6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB2 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,6,4) + w (6,4,4) + w (7,6,6) = 2 := h.triple (5,6,4) (6,4,4) (7,6,6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB3 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,4,4) + w (6,5,6) + w (6,7,4) = 2 := h.triple (6,4,4) (6,5,6) (6,7,4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB4 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,5,6) + w (6,3,5) + w (7,6,5) = 2 := h.triple (5,5,6) (6,3,5) (7,6,5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB5 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,5,6) + w (5,6,5) + w (6,5,5) = 2 := h.triple (5,5,6) (5,6,5) (6,5,5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB6 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,6,5) + w (6,5,3) + w (7,5,6) = 2 := h.triple (5,6,5) (6,5,3) (7,5,6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB7 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,5,7) + w (7,0,4) + w (7,6,4) = 2 := h.triple (6,5,7) (7,0,4) (7,6,4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB8 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,6,5) + w (6,5,7) + w (7,5,4) = 2 := h.triple (5,6,5) (6,5,7) (7,5,4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB9 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,4,7) + w (6,10,7) + w (7,5,4) = 2 := h.triple (6,4,7) (6,10,7) (7,5,4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB10 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,4,4) + w (6,4,7) + w (6,6,5) = 2 := h.triple (6,4,4) (6,4,7) (6,6,5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB11 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,5,6) + w (6,4,5) + w (6,6,5) = 2 := h.triple (5,5,6) (6,4,5) (6,6,5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB12 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,4,5) + w (6,6,3) + w (6,6,6) = 2 := h.triple (6,4,5) (6,6,3) (6,6,6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB13 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,6,4) + w (6,6,6) + w (7,4,4) = 2 := h.triple (5,6,4) (6,6,6) (7,4,4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB14 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,7,5) + w (7,4,4) + w (7,4,10) = 2 := h.triple (6,7,5) (7,4,4) (7,4,10) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB15 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,5,6) + w (6,7,5) + w (7,4,5) = 2 := h.triple (5,5,6) (6,7,5) (7,4,5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB16 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,7,0) + w (6,7,6) + w (7,4,5) = 2 := h.triple (6,7,0) (6,7,6) (7,4,5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB17 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,4,6) + w (6,5,4) + w (6,7,6) = 2 := h.triple (6,4,6) (6,5,4) (6,7,6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB18 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,6,6) + w (6,4,6) + w (7,6,4) = 2 := h.triple (5,6,6) (6,4,6) (7,6,4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB19 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,10,7) + w (10,4,5) ≤ 2 := h.pair (6,10,7) (10,4,5) (by decide) (by decide) (by decide)
private theorem rowB20 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,5,6) + w (6,10,5) + w (10,4,5) = 2 := h.triple (5,5,6) (6,10,5) (10,4,5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB21 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,10,5) + w (10,4,7) ≤ 2 := h.pair (6,10,5) (10,4,7) (by decide) (by decide) (by decide)
private theorem rowB22 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,7,6) + w (6,6,3) + w (10,4,7) = 2 := h.triple (5,7,6) (6,6,3) (10,4,7) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB23 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,6,3) + w (5,7,6) + w (6,5,5) = 2 := h.triple (5,6,3) (5,7,6) (6,5,5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB24 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (7,0,4) + w (8,6,6) ≤ 2 := h.pair (7,0,4) (8,6,6) (by decide) (by decide) (by decide)
private theorem rowB25 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,6,4) + w (7,2,2) + w (8,6,6) = 2 := h.triple (5,6,4) (7,2,2) (8,6,6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB26 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (7,2,2) + w (8,7,5) ≤ 2 := h.pair (7,2,2) (8,7,5) (by decide) (by decide) (by decide)
private theorem rowB27 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,5,6) + w (7,2,5) + w (8,7,5) = 2 := h.triple (5,5,6) (7,2,5) (8,7,5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB28 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (7,2,5) + w (8,7,8) ≤ 2 := h.pair (7,2,5) (8,7,8) (by decide) (by decide) (by decide)
private theorem rowB29 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,2,6) + w (6,5,4) + w (8,7,8) = 2 := h.triple (6,2,6) (6,5,4) (8,7,8) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB30 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,2,6) + w (7,6,6) ≤ 2 := h.pair (6,2,6) (7,6,6) (by decide) (by decide) (by decide)
private theorem rowB31 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,3,4) + w (6,3,10) + w (7,6,5) = 2 := h.triple (6,3,4) (6,3,10) (7,6,5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB32 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,3,4) + w (6,5,6) + w (6,6,4) = 2 := h.triple (6,3,4) (6,5,6) (6,6,4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB33 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,6,6) + w (6,6,4) + w (7,4,6) = 2 := h.triple (5,6,6) (6,6,4) (7,4,6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB34 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,4,5) + w (6,6,4) + w (6,6,7) = 2 := h.triple (6,4,5) (6,6,4) (6,6,7) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB35 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,0,3) + w (6,6,3) + w (7,5,6) = 2 := h.triple (6,0,3) (6,6,3) (7,5,6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB36 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,0,3) + w (10,6,5) ≤ 2 := h.pair (6,0,3) (10,6,5) (by decide) (by decide) (by decide)
private theorem rowB37 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,3,6) + w (6,5,4) + w (6,6,6) = 2 := h.triple (6,3,6) (6,5,4) (6,6,6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB38 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,5,3) + w (7,4,6) + w (7,10,6) = 2 := h.triple (6,5,3) (7,4,6) (7,10,6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB39 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (7,10,6) + w (8,4,4) ≤ 2 := h.pair (7,10,6) (8,4,4) (by decide) (by decide) (by decide)
private theorem rowB40 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,6,4) + w (7,8,8) + w (8,4,4) = 2 := h.triple (5,6,4) (7,8,8) (8,4,4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB41 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (7,8,8) + w (8,3,5) ≤ 2 := h.pair (7,8,8) (8,3,5) (by decide) (by decide) (by decide)
private theorem rowB42 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,5,6) + w (7,8,5) + w (8,3,5) = 2 := h.triple (5,5,6) (7,8,5) (8,3,5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB43 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (7,8,5) + w (8,3,2) ≤ 2 := h.pair (7,8,5) (8,3,2) (by decide) (by decide) (by decide)
private theorem rowB44 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,5,6) + w (6,8,4) + w (8,3,2) = 2 := h.triple (6,5,6) (6,8,4) (8,3,2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB45 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,8,4) + w (7,4,4) ≤ 2 := h.pair (6,8,4) (7,4,4) (by decide) (by decide) (by decide)
private theorem rowB46 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,5,6) + w (6,0,5) + w (10,6,5) = 2 := h.triple (5,5,6) (6,0,5) (10,6,5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB47 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,0,5) + w (10,6,3) ≤ 2 := h.pair (6,0,5) (10,6,3) (by decide) (by decide) (by decide)
private theorem rowB48 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,0,4) + w (10,6,5) ≤ 2 := h.pair (6,0,4) (10,6,5) (by decide) (by decide) (by decide)
private theorem rowB49 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,0,4) + w (6,5,6) + w (10,7,0) = 2 := h.triple (6,0,4) (6,5,6) (10,7,0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB50 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (7,0,5) + w (10,7,0) ≤ 2 := h.pair (7,0,5) (10,7,0) (by decide) (by decide) (by decide)
private theorem rowB51 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,5,6) + w (7,0,5) + w (10,7,5) = 2 := h.triple (5,5,6) (7,0,5) (10,7,5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB52 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (7,0,0) + w (10,7,5) ≤ 2 := h.pair (7,0,0) (10,7,5) (by decide) (by decide) (by decide)
private theorem rowB53 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,6,4) + w (7,0,0) + w (10,6,6) = 2 := h.triple (5,6,4) (7,0,0) (10,6,6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB54 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,1,4) + w (10,6,6) ≤ 2 := h.pair (6,1,4) (10,6,6) (by decide) (by decide) (by decide)
private theorem rowB55 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,1,4) + w (6,5,6) + w (7,6,3) = 2 := h.triple (6,1,4) (6,5,6) (7,6,3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB56 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,3,5) + w (7,6,3) + w (9,7,10) = 2 := h.triple (6,3,5) (7,6,3) (9,7,10) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB57 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,7,6) + w (6,4,7) + w (10,6,3) = 2 := h.triple (5,7,6) (6,4,7) (10,6,3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB58 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,7,4) + w (6,7,10) + w (7,4,5) = 2 := h.triple (6,7,4) (6,7,10) (7,4,5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB59 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,3,0) + w (6,3,6) + w (7,6,5) = 2 := h.triple (6,3,0) (6,3,6) (7,6,5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB60 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,4,3) + w (6,4,6) + w (6,6,5) = 2 := h.triple (6,4,3) (6,4,6) (6,6,5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB61 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,7,5) + w (7,4,0) + w (7,4,6) = 2 := h.triple (6,7,5) (7,4,0) (7,4,6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB62 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,0,7) + w (6,6,7) + w (7,5,4) = 2 := h.triple (6,0,7) (6,6,7) (7,5,4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB63 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,0,7) + w (10,6,5) ≤ 2 := h.pair (6,0,7) (10,6,5) (by decide) (by decide) (by decide)
private theorem rowB64 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,5,7) + w (7,4,4) + w (7,10,4) = 2 := h.triple (6,5,7) (7,4,4) (7,10,4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB65 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (7,10,4) + w (8,4,6) ≤ 2 := h.pair (7,10,4) (8,4,6) (by decide) (by decide) (by decide)
private theorem rowB66 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,6,6) + w (7,8,2) + w (8,4,6) = 2 := h.triple (5,6,6) (7,8,2) (8,4,6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB67 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (7,8,2) + w (8,3,5) ≤ 2 := h.pair (7,8,2) (8,3,5) (by decide) (by decide) (by decide)
private theorem rowB68 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (7,8,5) + w (8,3,8) ≤ 2 := h.pair (7,8,5) (8,3,8) (by decide) (by decide) (by decide)
private theorem rowB69 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,5,4) + w (6,8,6) + w (8,3,8) = 2 := h.triple (6,5,4) (6,8,6) (8,3,8) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB70 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,8,6) + w (7,4,6) ≤ 2 := h.pair (6,8,6) (7,4,6) (by decide) (by decide) (by decide)
private theorem rowB71 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,0,5) + w (10,6,7) ≤ 2 := h.pair (6,0,5) (10,6,7) (by decide) (by decide) (by decide)
private theorem rowB72 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,6,6) + w (7,0,10) + w (10,6,4) = 2 := h.triple (5,6,6) (7,0,10) (10,6,4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB73 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,1,6) + w (10,6,4) ≤ 2 := h.pair (6,1,6) (10,6,4) (by decide) (by decide) (by decide)
private theorem rowB74 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,1,6) + w (6,5,4) + w (7,6,7) = 2 := h.triple (6,1,6) (6,5,4) (7,6,7) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB75 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,3,5) + w (7,6,7) + w (9,7,0) = 2 := h.triple (6,3,5) (7,6,7) (9,7,0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB76 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,7,4) + w (6,4,3) + w (10,6,7) = 2 := h.triple (5,7,4) (6,4,3) (10,6,7) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB77 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,6,7) + w (5,7,4) + w (6,5,5) = 2 := h.triple (5,6,7) (5,7,4) (6,5,5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB78 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (7,0,10) + w (10,3,1) ≤ 2 := h.pair (7,0,10) (10,3,1) (by decide) (by decide) (by decide)
private theorem rowB79 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,7,4) + w (7,6,7) + w (10,3,1) = 2 := h.triple (5,7,4) (7,6,7) (10,3,1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB80 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,5,3) + w (7,0,6) + w (7,6,6) = 2 := h.triple (6,5,3) (7,0,6) (7,6,6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB81 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,4,3) + w (6,10,3) + w (7,5,6) = 2 := h.triple (6,4,3) (6,10,3) (7,5,6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB82 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,10,3) + w (10,4,5) ≤ 2 := h.pair (6,10,3) (10,4,5) (by decide) (by decide) (by decide)
private theorem rowB83 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,10,5) + w (10,4,3) ≤ 2 := h.pair (6,10,5) (10,4,3) (by decide) (by decide) (by decide)
private theorem rowB84 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,7,4) + w (6,6,7) + w (10,4,3) = 2 := h.triple (5,7,4) (6,6,7) (10,4,3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB85 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (7,0,6) + w (8,6,4) ≤ 2 := h.pair (7,0,6) (8,6,4) (by decide) (by decide) (by decide)
private theorem rowB86 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (5,6,6) + w (7,2,8) + w (8,6,4) = 2 := h.triple (5,6,6) (7,2,8) (8,6,4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB87 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (7,2,8) + w (8,7,5) ≤ 2 := h.pair (7,2,8) (8,7,5) (by decide) (by decide) (by decide)
private theorem rowB88 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (7,2,5) + w (8,7,2) ≤ 2 := h.pair (7,2,5) (8,7,2) (by decide) (by decide) (by decide)
private theorem rowB89 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,2,4) + w (6,5,6) + w (8,7,2) = 2 := h.triple (6,2,4) (6,5,6) (8,7,2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem rowB90 (w : Ray3 → ℤ) (h : FrameLaws w) :
    w (6,2,4) + w (7,6,4) ≤ 2 := h.pair (6,2,4) (7,6,4) (by decide) (by decide) (by decide)

theorem no_frame_caseB (w : Ray3 → ℤ) (h : FrameLaws w)
    (p188 : w (6,5,5) = 1)
    (p191 : w (5,6,5) = 1)
    : False := by
  have b192 : 1 ≤ w (5,6,5) := le_of_eq p191.symm
  have b193 : w (5,6,5) ≤ 1 := le_of_eq p191
  have b189 : 1 ≤ w (6,5,5) := le_of_eq p188.symm
  have b190 : w (6,5,5) ≤ 1 := le_of_eq p188
  have b194 : w (5,6,4) ≤ 1 :=
    le_triple_0 (w (5,6,4)) (w (5,6,6)) (w (6,5,5)) 0 1 (rowB0 w h) ((h.bound (5,6,6) (by decide)).1) (b189)
  have b196 : w (6,5,4) ≤ 1 :=
    le_triple_1 (w (5,6,5)) (w (6,5,4)) (w (6,5,6)) 1 0 (rowB1 w h) (b192) ((h.bound (6,5,6) (by decide)).1)
  have b197 : w (6,5,6) ≤ 1 :=
    le_triple_2 (w (5,6,5)) (w (6,5,4)) (w (6,5,6)) 1 0 (rowB1 w h) (b192) ((h.bound (6,5,4) (by decide)).1)
  have b198 : w (5,5,6) ≤ 0 :=
    le_triple_0 (w (5,5,6)) (w (5,6,5)) (w (6,5,5)) 1 1 (rowB5 w h) (b192) (b189)
  have b199 : w (6,5,3) ≤ 1 :=
    le_triple_1 (w (5,6,5)) (w (6,5,3)) (w (7,5,6)) 1 0 (rowB6 w h) (b192) ((h.bound (7,5,6) (by decide)).1)
  have b200 : w (7,5,6) ≤ 1 :=
    le_triple_2 (w (5,6,5)) (w (6,5,3)) (w (7,5,6)) 1 0 (rowB6 w h) (b192) ((h.bound (6,5,3) (by decide)).1)
  have b201 : w (6,5,7) ≤ 1 :=
    le_triple_1 (w (5,6,5)) (w (6,5,7)) (w (7,5,4)) 1 0 (rowB8 w h) (b192) ((h.bound (7,5,4) (by decide)).1)
  have b202 : w (7,5,4) ≤ 1 :=
    le_triple_2 (w (5,6,5)) (w (6,5,7)) (w (7,5,4)) 1 0 (rowB8 w h) (b192) ((h.bound (6,5,7) (by decide)).1)
  have b204 : w (5,7,6) ≤ 1 :=
    le_triple_1 (w (5,6,3)) (w (5,7,6)) (w (6,5,5)) 0 1 (rowB23 w h) ((h.bound (5,6,3) (by decide)).1) (b189)
  have b206 : w (5,7,4) ≤ 1 :=
    le_triple_1 (w (5,6,7)) (w (5,7,4)) (w (6,5,5)) 0 1 (rowB77 w h) ((h.bound (5,6,7) (by decide)).1) (b189)
  rcases split01 (w (6,5,6)) ((h.bound (6,5,6) (by decide)).1) (b197) with p207 | p1051
  ·
    have b209 : w (6,5,6) ≤ 0 := le_of_eq p207
    have b210 : 1 ≤ w (6,5,4) :=
      ge_triple_1 (w (5,6,5)) (w (6,5,4)) (w (6,5,6)) 1 0 (rowB1 w h) (b193) (b209)
    have b211 : w (6,4,6) ≤ 1 :=
      le_triple_0 (w (6,4,6)) (w (6,5,4)) (w (6,7,6)) 1 0 (rowB17 w h) (b210) ((h.bound (6,7,6) (by decide)).1)
    have b216 : w (6,6,6) ≤ 1 :=
      le_triple_2 (w (6,3,6)) (w (6,5,4)) (w (6,6,6)) 0 1 (rowB37 w h) ((h.bound (6,3,6) (by decide)).1) (b210)
    rcases split01 (w (5,6,4)) ((h.bound (5,6,4) (by decide)).1) (b194) with p221 | p610
    ·
      have b223 : w (5,6,4) ≤ 0 := le_of_eq p221
      have b224 : 1 ≤ w (5,6,6) :=
        ge_triple_1 (w (5,6,4)) (w (5,6,6)) (w (6,5,5)) 0 1 (rowB0 w h) (b223) (b190)
      have b225 : 1 ≤ w (7,4,4) :=
        ge_triple_2 (w (5,6,4)) (w (6,6,6)) (w (7,4,4)) 0 1 (rowB13 w h) (b223) (b216)
      have b227 : w (6,6,4) ≤ 1 :=
        le_triple_1 (w (5,6,6)) (w (6,6,4)) (w (7,4,6)) 1 0 (rowB33 w h) (b224) ((h.bound (7,4,6) (by decide)).1)
      have b228 : w (7,4,6) ≤ 1 :=
        le_triple_2 (w (5,6,6)) (w (6,6,4)) (w (7,4,6)) 1 0 (rowB33 w h) (b224) ((h.bound (6,6,4) (by decide)).1)
      have b235 : w (6,7,5) ≤ 1 :=
        le_triple_0 (w (6,7,5)) (w (7,4,4)) (w (7,4,10)) 1 0 (rowB14 w h) (b225) ((h.bound (7,4,10) (by decide)).1)
      have b237 : w (6,8,4) ≤ 1 :=
        le_pair_0 (w (6,8,4)) (w (7,4,4)) 1 (rowB45 w h) (b225)
      have b239 : 1 ≤ w (6,3,4) :=
        ge_triple_0 (w (6,3,4)) (w (6,5,6)) (w (6,6,4)) 0 1 (rowB32 w h) (b209) (b227)
      have b240 : 1 ≤ w (7,4,5) :=
        ge_triple_2 (w (5,5,6)) (w (6,7,5)) (w (7,4,5)) 0 1 (rowB15 w h) (b198) (b235)
      have b241 : 1 ≤ w (8,3,2) :=
        ge_triple_2 (w (6,5,6)) (w (6,8,4)) (w (8,3,2)) 0 1 (rowB44 w h) (b209) (b237)
      have b243 : w (7,6,5) ≤ 1 :=
        le_triple_2 (w (6,3,4)) (w (6,3,10)) (w (7,6,5)) 1 0 (rowB31 w h) (b239) ((h.bound (6,3,10) (by decide)).1)
      have b245 : w (6,7,4) ≤ 1 :=
        le_triple_0 (w (6,7,4)) (w (6,7,10)) (w (7,4,5)) 0 1 (rowB58 w h) ((h.bound (6,7,10) (by decide)).1) (b240)
      have b247 : w (7,8,5) ≤ 1 :=
        le_pair_0 (w (7,8,5)) (w (8,3,2)) 1 (rowB43 w h) (b241)
      have b248 : 1 ≤ w (6,3,5) :=
        ge_triple_1 (w (5,5,6)) (w (6,3,5)) (w (7,6,5)) 0 1 (rowB4 w h) (b198) (b243)
      have b249 : 1 ≤ w (6,4,4) :=
        ge_triple_0 (w (6,4,4)) (w (6,5,6)) (w (6,7,4)) 0 1 (rowB3 w h) (b209) (b245)
      have b250 : 1 ≤ w (8,3,5) :=
        ge_triple_2 (w (5,5,6)) (w (7,8,5)) (w (8,3,5)) 0 1 (rowB42 w h) (b198) (b247)
      have b251 : w (7,6,3) ≤ 1 :=
        le_triple_1 (w (6,3,5)) (w (7,6,3)) (w (9,7,10)) 1 0 (rowB56 w h) (b248) ((h.bound (9,7,10) (by decide)).1)
      have b256 : w (6,6,5) ≤ 1 :=
        le_triple_2 (w (6,4,4)) (w (6,4,7)) (w (6,6,5)) 1 0 (rowB10 w h) (b249) ((h.bound (6,4,7) (by decide)).1)
      have b257 : w (7,8,8) ≤ 1 :=
        le_pair_0 (w (7,8,8)) (w (8,3,5)) 1 (rowB41 w h) (b250)
      have b258 : 1 ≤ w (6,1,4) :=
        ge_triple_0 (w (6,1,4)) (w (6,5,6)) (w (7,6,3)) 0 1 (rowB55 w h) (b209) (b251)
      have b259 : 1 ≤ w (6,4,5) :=
        ge_triple_1 (w (5,5,6)) (w (6,4,5)) (w (6,6,5)) 0 1 (rowB11 w h) (b198) (b256)
      have b260 : 1 ≤ w (8,4,4) :=
        ge_triple_2 (w (5,6,4)) (w (7,8,8)) (w (8,4,4)) 0 1 (rowB40 w h) (b223) (b257)
      have b261 : w (10,6,6) ≤ 1 :=
        le_pair_1 (w (6,1,4)) (w (10,6,6)) 1 (rowB54 w h) (b258)
      have b264 : w (7,10,6) ≤ 1 :=
        le_pair_0 (w (7,10,6)) (w (8,4,4)) 1 (rowB39 w h) (b260)
      have b265 : 1 ≤ w (7,0,0) :=
        ge_triple_1 (w (5,6,4)) (w (7,0,0)) (w (10,6,6)) 0 1 (rowB53 w h) (b223) (b261)
      have b266 : w (10,7,5) ≤ 1 :=
        le_pair_1 (w (7,0,0)) (w (10,7,5)) 1 (rowB52 w h) (b265)
      have b267 : 1 ≤ w (7,0,5) :=
        ge_triple_1 (w (5,5,6)) (w (7,0,5)) (w (10,7,5)) 0 1 (rowB51 w h) (b198) (b266)
      have b268 : w (10,7,0) ≤ 1 :=
        le_pair_1 (w (7,0,5)) (w (10,7,0)) 1 (rowB50 w h) (b267)
      have b269 : 1 ≤ w (6,0,4) :=
        ge_triple_0 (w (6,0,4)) (w (6,5,6)) (w (10,7,0)) 0 1 (rowB49 w h) (b209) (b268)
      have b270 : w (10,6,5) ≤ 1 :=
        le_pair_1 (w (6,0,4)) (w (10,6,5)) 1 (rowB48 w h) (b269)
      have b271 : 1 ≤ w (6,0,5) :=
        ge_triple_1 (w (5,5,6)) (w (6,0,5)) (w (10,6,5)) 0 1 (rowB46 w h) (b198) (b270)
      have b273 : w (10,6,7) ≤ 1 :=
        le_pair_1 (w (6,0,5)) (w (10,6,7)) 1 (rowB71 w h) (b271)
      rcases split01 (w (5,7,4)) ((h.bound (5,7,4) (by decide)).1) (b206) with p274 | p448
      ·
        have b276 : w (5,7,4) ≤ 0 := le_of_eq p274
        have b277 : 1 ≤ w (6,4,3) :=
          ge_triple_1 (w (5,7,4)) (w (6,4,3)) (w (10,6,7)) 0 1 (rowB76 w h) (b276) (b273)
        rcases split12 (w (7,4,4)) (b225) ((h.bound (7,4,4) (by decide)).2) with p285 | p373
        ·
          have b287 : w (7,4,4) ≤ 1 := le_of_eq p285
          have b288 : 1 ≤ w (6,6,6) :=
            ge_triple_1 (w (5,6,4)) (w (6,6,6)) (w (7,4,4)) 0 1 (rowB13 w h) (b223) (b287)
          have b289 : w (6,4,5) ≤ 1 :=
            le_triple_0 (w (6,4,5)) (w (6,6,3)) (w (6,6,6)) 0 1 (rowB12 w h) ((h.bound (6,6,3) (by decide)).1) (b288)
          have b292 : 1 ≤ w (6,6,5) :=
            ge_triple_2 (w (5,5,6)) (w (6,4,5)) (w (6,6,5)) 0 1 (rowB11 w h) (b198) (b289)
          have b297 : w (6,4,7) ≤ 0 :=
            le_triple_1 (w (6,4,4)) (w (6,4,7)) (w (6,6,5)) 1 1 (rowB10 w h) (b249) (b292)
          have b302 : 1 ≤ w (6,10,7) :=
            ge_triple_1 (w (6,4,7)) (w (6,10,7)) (w (7,5,4)) 0 1 (rowB9 w h) (b297) (b202)
          have b305 : 1 ≤ w (10,6,3) :=
            ge_triple_2 (w (5,7,6)) (w (6,4,7)) (w (10,6,3)) 1 0 (rowB57 w h) (b204) (b297)
          have b312 : w (10,4,5) ≤ 1 :=
            le_pair_1 (w (6,10,7)) (w (10,4,5)) 1 (rowB19 w h) (b302)
          have b317 : w (6,0,5) ≤ 1 :=
            le_pair_0 (w (6,0,5)) (w (10,6,3)) 1 (rowB47 w h) (b305)
          have b323 : 1 ≤ w (6,10,5) :=
            ge_triple_1 (w (5,5,6)) (w (6,10,5)) (w (10,4,5)) 0 1 (rowB20 w h) (b198) (b312)
          have b325 : 1 ≤ w (10,6,5) :=
            ge_triple_2 (w (5,5,6)) (w (6,0,5)) (w (10,6,5)) 0 1 (rowB46 w h) (b198) (b317)
          have b330 : w (10,4,3) ≤ 1 :=
            le_pair_1 (w (6,10,5)) (w (10,4,3)) 1 (rowB83 w h) (b323)
          have b332 : w (6,0,4) ≤ 1 :=
            le_pair_0 (w (6,0,4)) (w (10,6,5)) 1 (rowB48 w h) (b325)
          have b335 : 1 ≤ w (6,6,7) :=
            ge_triple_1 (w (5,7,4)) (w (6,6,7)) (w (10,4,3)) 0 1 (rowB84 w h) (b276) (b330)
          have b337 : 1 ≤ w (10,7,0) :=
            ge_triple_2 (w (6,0,4)) (w (6,5,6)) (w (10,7,0)) 1 0 (rowB49 w h) (b332) (b209)
          have b342 : w (6,6,4) ≤ 0 :=
            le_triple_1 (w (6,4,5)) (w (6,6,4)) (w (6,6,7)) 1 1 (rowB34 w h) (b259) (b335)
          have b346 : w (7,0,5) ≤ 1 :=
            le_pair_0 (w (7,0,5)) (w (10,7,0)) 1 (rowB50 w h) (b337)
          have b349 : 2 ≤ w (6,3,4) :=
            ge_triple_0 (w (6,3,4)) (w (6,5,6)) (w (6,6,4)) 0 0 (rowB32 w h) (b209) (b342)
          have b353 : 1 ≤ w (10,7,5) :=
            ge_triple_2 (w (5,5,6)) (w (7,0,5)) (w (10,7,5)) 0 1 (rowB51 w h) (b198) (b346)
          have b356 : w (7,6,5) ≤ 0 :=
            le_triple_2 (w (6,3,4)) (w (6,3,10)) (w (7,6,5)) 2 0 (rowB31 w h) (b349) ((h.bound (6,3,10) (by decide)).1)
          have b359 : w (7,0,0) ≤ 1 :=
            le_pair_0 (w (7,0,0)) (w (10,7,5)) 1 (rowB52 w h) (b353)
          have b360 : 2 ≤ w (6,3,5) :=
            ge_triple_1 (w (5,5,6)) (w (6,3,5)) (w (7,6,5)) 0 0 (rowB4 w h) (b198) (b356)
          have b363 : 1 ≤ w (10,6,6) :=
            ge_triple_2 (w (5,6,4)) (w (7,0,0)) (w (10,6,6)) 0 1 (rowB53 w h) (b223) (b359)
          have b364 : w (7,6,3) ≤ 0 :=
            le_triple_1 (w (6,3,5)) (w (7,6,3)) (w (9,7,10)) 2 0 (rowB56 w h) (b360) ((h.bound (9,7,10) (by decide)).1)
          have b369 : w (6,1,4) ≤ 1 :=
            le_pair_0 (w (6,1,4)) (w (10,6,6)) 1 (rowB54 w h) (b363)
          have b370 : 2 ≤ w (6,1,4) :=
            ge_triple_0 (w (6,1,4)) (w (6,5,6)) (w (7,6,3)) 0 0 (rowB55 w h) (b209) (b364)
          exact bounds_conflict (w (6,1,4)) 2 1 (b370) (b369) (by decide)
        ·
          have b374 : 2 ≤ w (7,4,4) := le_of_eq p373.symm
          have b377 : w (6,7,5) ≤ 0 :=
            le_triple_0 (w (6,7,5)) (w (7,4,4)) (w (7,4,10)) 2 0 (rowB14 w h) (b374) ((h.bound (7,4,10) (by decide)).1)
          have b383 : 2 ≤ w (7,4,5) :=
            ge_triple_2 (w (5,5,6)) (w (6,7,5)) (w (7,4,5)) 0 0 (rowB15 w h) (b198) (b377)
          have b390 : w (6,7,6) ≤ 0 :=
            le_triple_1 (w (6,7,0)) (w (6,7,6)) (w (7,4,5)) 0 2 (rowB16 w h) ((h.bound (6,7,0) (by decide)).1) (b383)
          have b391 : w (6,7,4) ≤ 0 :=
            le_triple_0 (w (6,7,4)) (w (6,7,10)) (w (7,4,5)) 0 2 (rowB58 w h) ((h.bound (6,7,10) (by decide)).1) (b383)
          have b396 : 1 ≤ w (6,4,6) :=
            ge_triple_0 (w (6,4,6)) (w (6,5,4)) (w (6,7,6)) 1 0 (rowB17 w h) (b196) (b390)
          have b397 : 2 ≤ w (6,4,4) :=
            ge_triple_0 (w (6,4,4)) (w (6,5,6)) (w (6,7,4)) 0 0 (rowB3 w h) (b209) (b391)
          have b402 : w (6,6,5) ≤ 0 :=
            le_triple_2 (w (6,4,3)) (w (6,4,6)) (w (6,6,5)) 1 1 (rowB60 w h) (b277) (b396)
          have b404 : w (6,4,7) ≤ 0 :=
            le_triple_1 (w (6,4,4)) (w (6,4,7)) (w (6,6,5)) 2 0 (rowB10 w h) (b397) ((h.bound (6,6,5) (by decide)).1)
          have b410 : 2 ≤ w (6,4,5) :=
            ge_triple_1 (w (5,5,6)) (w (6,4,5)) (w (6,6,5)) 0 0 (rowB11 w h) (b198) (b402)
          have b412 : 1 ≤ w (6,10,7) :=
            ge_triple_1 (w (6,4,7)) (w (6,10,7)) (w (7,5,4)) 0 1 (rowB9 w h) (b404) (b202)
          have b422 : w (6,6,7) ≤ 0 :=
            le_triple_2 (w (6,4,5)) (w (6,6,4)) (w (6,6,7)) 2 0 (rowB34 w h) (b410) ((h.bound (6,6,4) (by decide)).1)
          have b423 : w (10,4,5) ≤ 1 :=
            le_pair_1 (w (6,10,7)) (w (10,4,5)) 1 (rowB19 w h) (b412)
          have b435 : 2 ≤ w (10,4,3) :=
            ge_triple_2 (w (5,7,4)) (w (6,6,7)) (w (10,4,3)) 0 0 (rowB84 w h) (b276) (b422)
          have b436 : 1 ≤ w (6,10,5) :=
            ge_triple_1 (w (5,5,6)) (w (6,10,5)) (w (10,4,5)) 0 1 (rowB20 w h) (b198) (b423)
          have b446 : w (6,10,5) ≤ 0 :=
            le_pair_0 (w (6,10,5)) (w (10,4,3)) 2 (rowB83 w h) (b435)
          exact bounds_conflict (w (6,10,5)) 1 0 (b436) (b446) (by decide)
      ·
        rcases split12 (w (7,4,4)) (b225) ((h.bound (7,4,4) (by decide)).2) with p455 | p531
        ·
          have b457 : w (7,4,4) ≤ 1 := le_of_eq p455
          have b458 : 1 ≤ w (6,6,6) :=
            ge_triple_1 (w (5,6,4)) (w (6,6,6)) (w (7,4,4)) 0 1 (rowB13 w h) (b223) (b457)
          have b459 : w (6,4,5) ≤ 1 :=
            le_triple_0 (w (6,4,5)) (w (6,6,3)) (w (6,6,6)) 0 1 (rowB12 w h) ((h.bound (6,6,3) (by decide)).1) (b458)
          have b460 : w (6,6,3) ≤ 0 :=
            le_triple_1 (w (6,4,5)) (w (6,6,3)) (w (6,6,6)) 1 1 (rowB12 w h) (b259) (b458)
          have b462 : 1 ≤ w (6,6,5) :=
            ge_triple_2 (w (5,5,6)) (w (6,4,5)) (w (6,6,5)) 0 1 (rowB11 w h) (b198) (b459)
          have b467 : w (6,4,7) ≤ 0 :=
            le_triple_1 (w (6,4,4)) (w (6,4,7)) (w (6,6,5)) 1 1 (rowB10 w h) (b249) (b462)
          have b473 : 1 ≤ w (10,6,3) :=
            ge_triple_2 (w (5,7,6)) (w (6,4,7)) (w (10,6,3)) 1 0 (rowB57 w h) (b204) (b467)
          have b482 : w (6,0,5) ≤ 1 :=
            le_pair_0 (w (6,0,5)) (w (10,6,3)) 1 (rowB47 w h) (b473)
          have b487 : 1 ≤ w (10,6,5) :=
            ge_triple_2 (w (5,5,6)) (w (6,0,5)) (w (10,6,5)) 0 1 (rowB46 w h) (b198) (b482)
          have b492 : w (6,0,3) ≤ 1 :=
            le_pair_0 (w (6,0,3)) (w (10,6,5)) 1 (rowB36 w h) (b487)
          have b493 : w (6,0,4) ≤ 1 :=
            le_pair_0 (w (6,0,4)) (w (10,6,5)) 1 (rowB48 w h) (b487)
          have b496 : 1 ≤ w (7,5,6) :=
            ge_triple_2 (w (6,0,3)) (w (6,6,3)) (w (7,5,6)) 1 0 (rowB35 w h) (b492) (b460)
          have b497 : 1 ≤ w (10,7,0) :=
            ge_triple_2 (w (6,0,4)) (w (6,5,6)) (w (10,7,0)) 1 0 (rowB49 w h) (b493) (b209)
          have b499 : w (6,5,3) ≤ 0 :=
            le_triple_1 (w (5,6,5)) (w (6,5,3)) (w (7,5,6)) 1 1 (rowB6 w h) (b192) (b496)
          have b500 : w (7,0,5) ≤ 1 :=
            le_pair_0 (w (7,0,5)) (w (10,7,0)) 1 (rowB50 w h) (b497)
          have b502 : 1 ≤ w (7,4,6) :=
            ge_triple_1 (w (6,5,3)) (w (7,4,6)) (w (7,10,6)) 0 1 (rowB38 w h) (b499) (b264)
          have b505 : 1 ≤ w (10,7,5) :=
            ge_triple_2 (w (5,5,6)) (w (7,0,5)) (w (10,7,5)) 0 1 (rowB51 w h) (b198) (b500)
          have b507 : w (6,6,4) ≤ 0 :=
            le_triple_1 (w (5,6,6)) (w (6,6,4)) (w (7,4,6)) 1 1 (rowB33 w h) (b224) (b502)
          have b510 : w (7,0,0) ≤ 1 :=
            le_pair_0 (w (7,0,0)) (w (10,7,5)) 1 (rowB52 w h) (b505)
          have b512 : 2 ≤ w (6,3,4) :=
            ge_triple_0 (w (6,3,4)) (w (6,5,6)) (w (6,6,4)) 0 0 (rowB32 w h) (b209) (b507)
          have b515 : 1 ≤ w (10,6,6) :=
            ge_triple_2 (w (5,6,4)) (w (7,0,0)) (w (10,6,6)) 0 1 (rowB53 w h) (b223) (b510)
          have b518 : w (7,6,5) ≤ 0 :=
            le_triple_2 (w (6,3,4)) (w (6,3,10)) (w (7,6,5)) 2 0 (rowB31 w h) (b512) ((h.bound (6,3,10) (by decide)).1)
          have b522 : w (6,1,4) ≤ 1 :=
            le_pair_0 (w (6,1,4)) (w (10,6,6)) 1 (rowB54 w h) (b515)
          have b524 : 2 ≤ w (6,3,5) :=
            ge_triple_1 (w (5,5,6)) (w (6,3,5)) (w (7,6,5)) 0 0 (rowB4 w h) (b198) (b518)
          have b527 : 1 ≤ w (7,6,3) :=
            ge_triple_2 (w (6,1,4)) (w (6,5,6)) (w (7,6,3)) 1 0 (rowB55 w h) (b522) (b209)
          have b528 : w (6,3,5) ≤ 1 :=
            le_triple_0 (w (6,3,5)) (w (7,6,3)) (w (9,7,10)) 1 0 (rowB56 w h) (b527) ((h.bound (9,7,10) (by decide)).1)
          exact bounds_conflict (w (6,3,5)) 2 1 (b524) (b528) (by decide)
        ·
          have b532 : 2 ≤ w (7,4,4) := le_of_eq p531.symm
          have b535 : w (6,7,5) ≤ 0 :=
            le_triple_0 (w (6,7,5)) (w (7,4,4)) (w (7,4,10)) 2 0 (rowB14 w h) (b532) ((h.bound (7,4,10) (by decide)).1)
          have b537 : w (6,8,4) ≤ 0 :=
            le_pair_0 (w (6,8,4)) (w (7,4,4)) 2 (rowB45 w h) (b532)
          have b541 : 2 ≤ w (7,4,5) :=
            ge_triple_2 (w (5,5,6)) (w (6,7,5)) (w (7,4,5)) 0 0 (rowB15 w h) (b198) (b535)
          have b543 : 2 ≤ w (8,3,2) :=
            ge_triple_2 (w (6,5,6)) (w (6,8,4)) (w (8,3,2)) 0 0 (rowB44 w h) (b209) (b537)
          have b549 : w (6,7,4) ≤ 0 :=
            le_triple_0 (w (6,7,4)) (w (6,7,10)) (w (7,4,5)) 0 2 (rowB58 w h) ((h.bound (6,7,10) (by decide)).1) (b541)
          have b551 : w (7,8,5) ≤ 0 :=
            le_pair_0 (w (7,8,5)) (w (8,3,2)) 2 (rowB43 w h) (b543)
          have b556 : 2 ≤ w (6,4,4) :=
            ge_triple_0 (w (6,4,4)) (w (6,5,6)) (w (6,7,4)) 0 0 (rowB3 w h) (b209) (b549)
          have b557 : 2 ≤ w (8,3,5) :=
            ge_triple_2 (w (5,5,6)) (w (7,8,5)) (w (8,3,5)) 0 0 (rowB42 w h) (b198) (b551)
          have b561 : w (6,4,7) ≤ 0 :=
            le_triple_1 (w (6,4,4)) (w (6,4,7)) (w (6,6,5)) 2 0 (rowB10 w h) (b556) ((h.bound (6,6,5) (by decide)).1)
          have b562 : w (6,6,5) ≤ 0 :=
            le_triple_2 (w (6,4,4)) (w (6,4,7)) (w (6,6,5)) 2 0 (rowB10 w h) (b556) ((h.bound (6,4,7) (by decide)).1)
          have b563 : w (7,8,8) ≤ 0 :=
            le_pair_0 (w (7,8,8)) (w (8,3,5)) 2 (rowB41 w h) (b557)
          have b570 : 1 ≤ w (10,6,3) :=
            ge_triple_2 (w (5,7,6)) (w (6,4,7)) (w (10,6,3)) 1 0 (rowB57 w h) (b204) (b561)
          have b571 : 2 ≤ w (6,4,5) :=
            ge_triple_1 (w (5,5,6)) (w (6,4,5)) (w (6,6,5)) 0 0 (rowB11 w h) (b198) (b562)
          have b573 : 2 ≤ w (8,4,4) :=
            ge_triple_2 (w (5,6,4)) (w (7,8,8)) (w (8,4,4)) 0 0 (rowB40 w h) (b223) (b563)
          have b580 : w (6,0,5) ≤ 1 :=
            le_pair_0 (w (6,0,5)) (w (10,6,3)) 1 (rowB47 w h) (b570)
          have b581 : w (6,6,3) ≤ 0 :=
            le_triple_1 (w (6,4,5)) (w (6,6,3)) (w (6,6,6)) 2 0 (rowB12 w h) (b571) ((h.bound (6,6,6) (by decide)).1)
          have b586 : w (7,10,6) ≤ 0 :=
            le_pair_0 (w (7,10,6)) (w (8,4,4)) 2 (rowB39 w h) (b573)
          have b591 : 1 ≤ w (10,6,5) :=
            ge_triple_2 (w (5,5,6)) (w (6,0,5)) (w (10,6,5)) 0 1 (rowB46 w h) (b198) (b580)
          have b597 : 1 ≤ w (6,5,3) :=
            ge_triple_0 (w (6,5,3)) (w (7,4,6)) (w (7,10,6)) 1 0 (rowB38 w h) (b228) (b586)
          have b601 : w (6,0,3) ≤ 1 :=
            le_pair_0 (w (6,0,3)) (w (10,6,5)) 1 (rowB36 w h) (b591)
          have b603 : 1 ≤ w (7,5,6) :=
            ge_triple_2 (w (6,0,3)) (w (6,6,3)) (w (7,5,6)) 1 0 (rowB35 w h) (b601) (b581)
          have b607 : w (5,6,5) ≤ 0 :=
            le_triple_0 (w (5,6,5)) (w (6,5,3)) (w (7,5,6)) 1 1 (rowB6 w h) (b597) (b603)
          exact bounds_conflict (w (5,6,5)) 1 0 (b192) (b607) (by decide)
    ·
      have b611 : 1 ≤ w (5,6,4) := le_of_eq p610.symm
      have b612 : w (5,6,4) ≤ 1 := le_of_eq p610
      have b613 : w (5,6,6) ≤ 0 :=
        le_triple_1 (w (5,6,4)) (w (5,6,6)) (w (6,5,5)) 1 1 (rowB0 w h) (b611) (b189)
      have b614 : w (6,4,4) ≤ 1 :=
        le_triple_1 (w (5,6,4)) (w (6,4,4)) (w (7,6,6)) 1 0 (rowB2 w h) (b611) ((h.bound (7,6,6) (by decide)).1)
      have b615 : w (7,6,6) ≤ 1 :=
        le_triple_2 (w (5,6,4)) (w (6,4,4)) (w (7,6,6)) 1 0 (rowB2 w h) (b611) ((h.bound (6,4,4) (by decide)).1)
      have b616 : w (7,4,4) ≤ 1 :=
        le_triple_2 (w (5,6,4)) (w (6,6,6)) (w (7,4,4)) 1 0 (rowB13 w h) (b611) ((h.bound (6,6,6) (by decide)).1)
      have b623 : 1 ≤ w (7,6,4) :=
        ge_triple_2 (w (5,6,6)) (w (6,4,6)) (w (7,6,4)) 0 1 (rowB18 w h) (b613) (b211)
      have b624 : 1 ≤ w (6,7,4) :=
        ge_triple_2 (w (6,4,4)) (w (6,5,6)) (w (6,7,4)) 1 0 (rowB3 w h) (b614) (b209)
      have b626 : w (6,2,4) ≤ 1 :=
        le_pair_0 (w (6,2,4)) (w (7,6,4)) 1 (rowB90 w h) (b623)
      have b628 : w (7,4,5) ≤ 1 :=
        le_triple_2 (w (6,7,4)) (w (6,7,10)) (w (7,4,5)) 1 0 (rowB58 w h) (b624) ((h.bound (6,7,10) (by decide)).1)
      have b629 : 1 ≤ w (8,7,2) :=
        ge_triple_2 (w (6,2,4)) (w (6,5,6)) (w (8,7,2)) 1 0 (rowB89 w h) (b626) (b209)
      have b630 : 1 ≤ w (6,7,5) :=
        ge_triple_1 (w (5,5,6)) (w (6,7,5)) (w (7,4,5)) 0 1 (rowB15 w h) (b198) (b628)
      have b631 : w (7,2,5) ≤ 1 :=
        le_pair_0 (w (7,2,5)) (w (8,7,2)) 1 (rowB88 w h) (b629)
      have b634 : w (7,4,6) ≤ 1 :=
        le_triple_2 (w (6,7,5)) (w (7,4,0)) (w (7,4,6)) 1 0 (rowB61 w h) (b630) ((h.bound (7,4,0) (by decide)).1)
      have b635 : 1 ≤ w (8,7,5) :=
        ge_triple_2 (w (5,5,6)) (w (7,2,5)) (w (8,7,5)) 0 1 (rowB27 w h) (b198) (b631)
      have b636 : 1 ≤ w (6,6,4) :=
        ge_triple_1 (w (5,6,6)) (w (6,6,4)) (w (7,4,6)) 0 1 (rowB33 w h) (b613) (b634)
      have b637 : w (7,2,8) ≤ 1 :=
        le_pair_0 (w (7,2,8)) (w (8,7,5)) 1 (rowB87 w h) (b635)
      have b639 : w (6,4,5) ≤ 1 :=
        le_triple_0 (w (6,4,5)) (w (6,6,4)) (w (6,6,7)) 1 0 (rowB34 w h) (b636) ((h.bound (6,6,7) (by decide)).1)
      have b641 : 1 ≤ w (8,6,4) :=
        ge_triple_2 (w (5,6,6)) (w (7,2,8)) (w (8,6,4)) 0 1 (rowB86 w h) (b613) (b637)
      have b642 : 1 ≤ w (6,6,5) :=
        ge_triple_2 (w (5,5,6)) (w (6,4,5)) (w (6,6,5)) 0 1 (rowB11 w h) (b198) (b639)
      have b643 : w (7,0,6) ≤ 1 :=
        le_pair_0 (w (7,0,6)) (w (8,6,4)) 1 (rowB85 w h) (b641)
      have b645 : w (6,4,3) ≤ 1 :=
        le_triple_0 (w (6,4,3)) (w (6,4,6)) (w (6,6,5)) 0 1 (rowB60 w h) ((h.bound (6,4,6) (by decide)).1) (b642)
      rcases split01 (w (5,7,4)) ((h.bound (5,7,4) (by decide)).1) (b206) with p646 | p819
      ·
        have b648 : w (5,7,4) ≤ 0 := le_of_eq p646
        have b649 : 1 ≤ w (10,6,7) :=
          ge_triple_2 (w (5,7,4)) (w (6,4,3)) (w (10,6,7)) 0 1 (rowB76 w h) (b648) (b645)
        have b653 : w (6,0,5) ≤ 1 :=
          le_pair_0 (w (6,0,5)) (w (10,6,7)) 1 (rowB71 w h) (b649)
        have b656 : 1 ≤ w (10,6,5) :=
          ge_triple_2 (w (5,5,6)) (w (6,0,5)) (w (10,6,5)) 0 1 (rowB46 w h) (b198) (b653)
        have b659 : w (6,0,3) ≤ 1 :=
          le_pair_0 (w (6,0,3)) (w (10,6,5)) 1 (rowB36 w h) (b656)
        rcases split01 (w (7,4,4)) ((h.bound (7,4,4) (by decide)).1) (b616) with p667 | p758
        ·
          have b669 : w (7,4,4) ≤ 0 := le_of_eq p667
          have b670 : 1 ≤ w (6,6,6) :=
            ge_triple_1 (w (5,6,4)) (w (6,6,6)) (w (7,4,4)) 1 0 (rowB13 w h) (b612) (b669)
          rcases split01 (w (7,4,6)) ((h.bound (7,4,6) (by decide)).1) (b634) with p680 | p717
          ·
            have b682 : w (7,4,6) ≤ 0 := le_of_eq p680
            have b683 : 2 ≤ w (6,6,4) :=
              ge_triple_1 (w (5,6,6)) (w (6,6,4)) (w (7,4,6)) 0 0 (rowB33 w h) (b613) (b682)
            have b686 : w (6,4,5) ≤ 0 :=
              le_triple_0 (w (6,4,5)) (w (6,6,4)) (w (6,6,7)) 2 0 (rowB34 w h) (b683) ((h.bound (6,6,7) (by decide)).1)
            have b687 : w (6,6,7) ≤ 0 :=
              le_triple_2 (w (6,4,5)) (w (6,6,4)) (w (6,6,7)) 0 2 (rowB34 w h) ((h.bound (6,4,5) (by decide)).1) (b683)
            have b688 : 2 ≤ w (6,6,5) :=
              ge_triple_2 (w (5,5,6)) (w (6,4,5)) (w (6,6,5)) 0 0 (rowB11 w h) (b198) (b686)
            have b692 : 2 ≤ w (10,4,3) :=
              ge_triple_2 (w (5,7,4)) (w (6,6,7)) (w (10,4,3)) 0 0 (rowB84 w h) (b648) (b687)
            have b694 : w (6,4,7) ≤ 0 :=
              le_triple_1 (w (6,4,4)) (w (6,4,7)) (w (6,6,5)) 0 2 (rowB10 w h) ((h.bound (6,4,4) (by decide)).1) (b688)
            have b700 : 1 ≤ w (6,10,7) :=
              ge_triple_1 (w (6,4,7)) (w (6,10,7)) (w (7,5,4)) 0 1 (rowB9 w h) (b694) (b202)
            have b701 : w (6,10,5) ≤ 0 :=
              le_pair_0 (w (6,10,5)) (w (10,4,3)) 2 (rowB83 w h) (b692)
            have b713 : w (10,4,5) ≤ 1 :=
              le_pair_1 (w (6,10,7)) (w (10,4,5)) 1 (rowB19 w h) (b700)
            have b714 : 1 ≤ w (5,5,6) :=
              ge_triple_0 (w (5,5,6)) (w (6,10,5)) (w (10,4,5)) 0 1 (rowB20 w h) (b701) (b713)
            exact bounds_conflict (w (5,5,6)) 1 0 (b714) (b198) (by decide)
          ·
            have b718 : 1 ≤ w (7,4,6) := le_of_eq p717.symm
            have b722 : w (6,7,5) ≤ 1 :=
              le_triple_0 (w (6,7,5)) (w (7,4,0)) (w (7,4,6)) 0 1 (rowB61 w h) ((h.bound (7,4,0) (by decide)).1) (b718)
            have b726 : 1 ≤ w (7,4,5) :=
              ge_triple_2 (w (5,5,6)) (w (6,7,5)) (w (7,4,5)) 0 1 (rowB15 w h) (b198) (b722)
            have b730 : w (6,7,4) ≤ 1 :=
              le_triple_0 (w (6,7,4)) (w (6,7,10)) (w (7,4,5)) 0 1 (rowB58 w h) ((h.bound (6,7,10) (by decide)).1) (b726)
            have b734 : 1 ≤ w (6,4,4) :=
              ge_triple_0 (w (6,4,4)) (w (6,5,6)) (w (6,7,4)) 0 1 (rowB3 w h) (b209) (b730)
            have b738 : w (7,6,6) ≤ 0 :=
              le_triple_2 (w (5,6,4)) (w (6,4,4)) (w (7,6,6)) 1 1 (rowB2 w h) (b611) (b734)
            have b740 : w (6,6,5) ≤ 1 :=
              le_triple_2 (w (6,4,4)) (w (6,4,7)) (w (6,6,5)) 1 0 (rowB10 w h) (b734) ((h.bound (6,4,7) (by decide)).1)
            have b742 : 1 ≤ w (6,5,3) :=
              ge_triple_0 (w (6,5,3)) (w (7,0,6)) (w (7,6,6)) 1 0 (rowB80 w h) (b643) (b738)
            have b747 : 1 ≤ w (6,4,5) :=
              ge_triple_1 (w (5,5,6)) (w (6,4,5)) (w (6,6,5)) 0 1 (rowB11 w h) (b198) (b740)
            have b748 : w (7,5,6) ≤ 0 :=
              le_triple_2 (w (5,6,5)) (w (6,5,3)) (w (7,5,6)) 1 1 (rowB6 w h) (b192) (b742)
            have b753 : w (6,6,3) ≤ 0 :=
              le_triple_1 (w (6,4,5)) (w (6,6,3)) (w (6,6,6)) 1 1 (rowB12 w h) (b747) (b670)
            have b755 : 2 ≤ w (6,0,3) :=
              ge_triple_0 (w (6,0,3)) (w (6,6,3)) (w (7,5,6)) 0 0 (rowB35 w h) (b753) (b748)
            exact bounds_conflict (w (6,0,3)) 2 1 (b755) (b659) (by decide)
        ·
          have b759 : 1 ≤ w (7,4,4) := le_of_eq p758.symm
          have b762 : w (6,7,5) ≤ 1 :=
            le_triple_0 (w (6,7,5)) (w (7,4,4)) (w (7,4,10)) 1 0 (rowB14 w h) (b759) ((h.bound (7,4,10) (by decide)).1)
          have b768 : 1 ≤ w (7,4,5) :=
            ge_triple_2 (w (5,5,6)) (w (6,7,5)) (w (7,4,5)) 0 1 (rowB15 w h) (b198) (b762)
          have b774 : w (6,7,4) ≤ 1 :=
            le_triple_0 (w (6,7,4)) (w (6,7,10)) (w (7,4,5)) 0 1 (rowB58 w h) ((h.bound (6,7,10) (by decide)).1) (b768)
          have b778 : 1 ≤ w (6,4,4) :=
            ge_triple_0 (w (6,4,4)) (w (6,5,6)) (w (6,7,4)) 0 1 (rowB3 w h) (b209) (b774)
          have b784 : w (6,4,7) ≤ 0 :=
            le_triple_1 (w (6,4,4)) (w (6,4,7)) (w (6,6,5)) 1 1 (rowB10 w h) (b778) (b642)
          have b785 : w (6,6,5) ≤ 1 :=
            le_triple_2 (w (6,4,4)) (w (6,4,7)) (w (6,6,5)) 1 0 (rowB10 w h) (b778) ((h.bound (6,4,7) (by decide)).1)
          have b790 : 1 ≤ w (6,10,7) :=
            ge_triple_1 (w (6,4,7)) (w (6,10,7)) (w (7,5,4)) 0 1 (rowB9 w h) (b784) (b202)
          have b793 : 1 ≤ w (6,4,5) :=
            ge_triple_1 (w (5,5,6)) (w (6,4,5)) (w (6,6,5)) 0 1 (rowB11 w h) (b198) (b785)
          have b798 : w (10,4,5) ≤ 1 :=
            le_pair_1 (w (6,10,7)) (w (10,4,5)) 1 (rowB19 w h) (b790)
          have b802 : w (6,6,7) ≤ 0 :=
            le_triple_2 (w (6,4,5)) (w (6,6,4)) (w (6,6,7)) 1 1 (rowB34 w h) (b793) (b636)
          have b807 : 1 ≤ w (6,10,5) :=
            ge_triple_1 (w (5,5,6)) (w (6,10,5)) (w (10,4,5)) 0 1 (rowB20 w h) (b198) (b798)
          have b812 : 2 ≤ w (10,4,3) :=
            ge_triple_2 (w (5,7,4)) (w (6,6,7)) (w (10,4,3)) 0 0 (rowB84 w h) (b648) (b802)
          have b817 : w (6,10,5) ≤ 0 :=
            le_pair_0 (w (6,10,5)) (w (10,4,3)) 2 (rowB83 w h) (b812)
          exact bounds_conflict (w (6,10,5)) 1 0 (b807) (b817) (by decide)
      ·
        have b821 : w (5,7,4) ≤ 1 := le_of_eq p819
        rcases split01 (w (7,4,4)) ((h.bound (7,4,4) (by decide)).1) (b616) with p826 | p962
        ·
          have b828 : w (7,4,4) ≤ 0 := le_of_eq p826
          have b829 : 1 ≤ w (6,6,6) :=
            ge_triple_1 (w (5,6,4)) (w (6,6,6)) (w (7,4,4)) 1 0 (rowB13 w h) (b612) (b828)
          rcases split01 (w (7,4,6)) ((h.bound (7,4,6) (by decide)).1) (b634) with p839 | p915
          ·
            have b841 : w (7,4,6) ≤ 0 := le_of_eq p839
            have b842 : 2 ≤ w (6,6,4) :=
              ge_triple_1 (w (5,6,6)) (w (6,6,4)) (w (7,4,6)) 0 0 (rowB33 w h) (b613) (b841)
            have b845 : w (6,4,5) ≤ 0 :=
              le_triple_0 (w (6,4,5)) (w (6,6,4)) (w (6,6,7)) 2 0 (rowB34 w h) (b842) ((h.bound (6,6,7) (by decide)).1)
            have b846 : w (6,6,7) ≤ 0 :=
              le_triple_2 (w (6,4,5)) (w (6,6,4)) (w (6,6,7)) 0 2 (rowB34 w h) ((h.bound (6,4,5) (by decide)).1) (b842)
            have b847 : 2 ≤ w (6,6,5) :=
              ge_triple_2 (w (5,5,6)) (w (6,4,5)) (w (6,6,5)) 0 0 (rowB11 w h) (b198) (b845)
            have b850 : 1 ≤ w (10,4,3) :=
              ge_triple_2 (w (5,7,4)) (w (6,6,7)) (w (10,4,3)) 1 0 (rowB84 w h) (b821) (b846)
            have b853 : w (6,4,3) ≤ 0 :=
              le_triple_0 (w (6,4,3)) (w (6,4,6)) (w (6,6,5)) 0 2 (rowB60 w h) ((h.bound (6,4,6) (by decide)).1) (b847)
            have b854 : w (6,4,6) ≤ 0 :=
              le_triple_1 (w (6,4,3)) (w (6,4,6)) (w (6,6,5)) 0 2 (rowB60 w h) ((h.bound (6,4,3) (by decide)).1) (b847)
            have b858 : w (6,10,5) ≤ 1 :=
              le_pair_0 (w (6,10,5)) (w (10,4,3)) 1 (rowB83 w h) (b850)
            have b866 : 2 ≤ w (7,6,4) :=
              ge_triple_2 (w (5,6,6)) (w (6,4,6)) (w (7,6,4)) 0 0 (rowB18 w h) (b613) (b854)
            have b868 : 1 ≤ w (10,4,5) :=
              ge_triple_2 (w (5,5,6)) (w (6,10,5)) (w (10,4,5)) 0 1 (rowB20 w h) (b198) (b858)
            have b876 : w (6,10,3) ≤ 1 :=
              le_pair_0 (w (6,10,3)) (w (10,4,5)) 1 (rowB82 w h) (b868)
            have b881 : w (6,2,4) ≤ 0 :=
              le_pair_0 (w (6,2,4)) (w (7,6,4)) 2 (rowB90 w h) (b866)
            have b888 : 1 ≤ w (7,5,6) :=
              ge_triple_2 (w (6,4,3)) (w (6,10,3)) (w (7,5,6)) 0 1 (rowB81 w h) (b853) (b876)
            have b890 : 2 ≤ w (8,7,2) :=
              ge_triple_2 (w (6,2,4)) (w (6,5,6)) (w (8,7,2)) 0 0 (rowB89 w h) (b881) (b209)
            have b895 : w (6,5,3) ≤ 0 :=
              le_triple_1 (w (5,6,5)) (w (6,5,3)) (w (7,5,6)) 1 1 (rowB6 w h) (b192) (b888)
            have b898 : w (7,2,5) ≤ 0 :=
              le_pair_0 (w (7,2,5)) (w (8,7,2)) 2 (rowB88 w h) (b890)
            have b901 : 1 ≤ w (7,0,6) :=
              ge_triple_1 (w (6,5,3)) (w (7,0,6)) (w (7,6,6)) 0 1 (rowB80 w h) (b895) (b615)
            have b903 : 2 ≤ w (8,7,5) :=
              ge_triple_2 (w (5,5,6)) (w (7,2,5)) (w (8,7,5)) 0 0 (rowB27 w h) (b198) (b898)
            have b906 : w (8,6,4) ≤ 1 :=
              le_pair_1 (w (7,0,6)) (w (8,6,4)) 1 (rowB85 w h) (b901)
            have b909 : w (7,2,8) ≤ 0 :=
              le_pair_0 (w (7,2,8)) (w (8,7,5)) 2 (rowB87 w h) (b903)
            have b912 : 1 ≤ w (5,6,6) :=
              ge_triple_0 (w (5,6,6)) (w (7,2,8)) (w (8,6,4)) 0 1 (rowB86 w h) (b909) (b906)
            exact bounds_conflict (w (5,6,6)) 1 0 (b912) (b613) (by decide)
          ·
            have b916 : 1 ≤ w (7,4,6) := le_of_eq p915.symm
            have b920 : w (6,7,5) ≤ 1 :=
              le_triple_0 (w (6,7,5)) (w (7,4,0)) (w (7,4,6)) 0 1 (rowB61 w h) ((h.bound (7,4,0) (by decide)).1) (b916)
            have b924 : 1 ≤ w (7,4,5) :=
              ge_triple_2 (w (5,5,6)) (w (6,7,5)) (w (7,4,5)) 0 1 (rowB15 w h) (b198) (b920)
            have b928 : w (6,7,4) ≤ 1 :=
              le_triple_0 (w (6,7,4)) (w (6,7,10)) (w (7,4,5)) 0 1 (rowB58 w h) ((h.bound (6,7,10) (by decide)).1) (b924)
            have b932 : 1 ≤ w (6,4,4) :=
              ge_triple_0 (w (6,4,4)) (w (6,5,6)) (w (6,7,4)) 0 1 (rowB3 w h) (b209) (b928)
            have b936 : w (7,6,6) ≤ 0 :=
              le_triple_2 (w (5,6,4)) (w (6,4,4)) (w (7,6,6)) 1 1 (rowB2 w h) (b611) (b932)
            have b937 : w (6,4,7) ≤ 0 :=
              le_triple_1 (w (6,4,4)) (w (6,4,7)) (w (6,6,5)) 1 1 (rowB10 w h) (b932) (b642)
            have b938 : w (6,6,5) ≤ 1 :=
              le_triple_2 (w (6,4,4)) (w (6,4,7)) (w (6,6,5)) 1 0 (rowB10 w h) (b932) ((h.bound (6,4,7) (by decide)).1)
            have b940 : 1 ≤ w (6,5,3) :=
              ge_triple_0 (w (6,5,3)) (w (7,0,6)) (w (7,6,6)) 1 0 (rowB80 w h) (b643) (b936)
            have b943 : 1 ≤ w (10,6,3) :=
              ge_triple_2 (w (5,7,6)) (w (6,4,7)) (w (10,6,3)) 1 0 (rowB57 w h) (b204) (b937)
            have b944 : 1 ≤ w (6,4,5) :=
              ge_triple_1 (w (5,5,6)) (w (6,4,5)) (w (6,6,5)) 0 1 (rowB11 w h) (b198) (b938)
            have b945 : w (7,5,6) ≤ 0 :=
              le_triple_2 (w (5,6,5)) (w (6,5,3)) (w (7,5,6)) 1 1 (rowB6 w h) (b192) (b940)
            have b949 : w (6,0,5) ≤ 1 :=
              le_pair_0 (w (6,0,5)) (w (10,6,3)) 1 (rowB47 w h) (b943)
            have b950 : w (6,6,3) ≤ 0 :=
              le_triple_1 (w (6,4,5)) (w (6,6,3)) (w (6,6,6)) 1 1 (rowB12 w h) (b944) (b829)
            have b952 : 2 ≤ w (6,0,3) :=
              ge_triple_0 (w (6,0,3)) (w (6,6,3)) (w (7,5,6)) 0 0 (rowB35 w h) (b950) (b945)
            have b956 : 1 ≤ w (10,6,5) :=
              ge_triple_2 (w (5,5,6)) (w (6,0,5)) (w (10,6,5)) 0 1 (rowB46 w h) (b198) (b949)
            have b960 : w (6,0,3) ≤ 1 :=
              le_pair_0 (w (6,0,3)) (w (10,6,5)) 1 (rowB36 w h) (b956)
            exact bounds_conflict (w (6,0,3)) 2 1 (b952) (b960) (by decide)
        ·
          have b963 : 1 ≤ w (7,4,4) := le_of_eq p962.symm
          have b966 : w (6,7,5) ≤ 1 :=
            le_triple_0 (w (6,7,5)) (w (7,4,4)) (w (7,4,10)) 1 0 (rowB14 w h) (b963) ((h.bound (7,4,10) (by decide)).1)
          have b972 : 1 ≤ w (7,4,5) :=
            ge_triple_2 (w (5,5,6)) (w (6,7,5)) (w (7,4,5)) 0 1 (rowB15 w h) (b198) (b966)
          have b979 : w (6,7,4) ≤ 1 :=
            le_triple_0 (w (6,7,4)) (w (6,7,10)) (w (7,4,5)) 0 1 (rowB58 w h) ((h.bound (6,7,10) (by decide)).1) (b972)
          have b983 : 1 ≤ w (6,4,4) :=
            ge_triple_0 (w (6,4,4)) (w (6,5,6)) (w (6,7,4)) 0 1 (rowB3 w h) (b209) (b979)
          have b988 : w (7,6,6) ≤ 0 :=
            le_triple_2 (w (5,6,4)) (w (6,4,4)) (w (7,6,6)) 1 1 (rowB2 w h) (b611) (b983)
          have b990 : w (6,6,5) ≤ 1 :=
            le_triple_2 (w (6,4,4)) (w (6,4,7)) (w (6,6,5)) 1 0 (rowB10 w h) (b983) ((h.bound (6,4,7) (by decide)).1)
          have b993 : 1 ≤ w (6,5,3) :=
            ge_triple_0 (w (6,5,3)) (w (7,0,6)) (w (7,6,6)) 1 0 (rowB80 w h) (b643) (b988)
          have b994 : 1 ≤ w (7,0,6) :=
            ge_triple_1 (w (6,5,3)) (w (7,0,6)) (w (7,6,6)) 1 0 (rowB80 w h) (b199) (b988)
          have b997 : 1 ≤ w (6,4,5) :=
            ge_triple_1 (w (5,5,6)) (w (6,4,5)) (w (6,6,5)) 0 1 (rowB11 w h) (b198) (b990)
          have b999 : w (7,5,6) ≤ 0 :=
            le_triple_2 (w (5,6,5)) (w (6,5,3)) (w (7,5,6)) 1 1 (rowB6 w h) (b192) (b993)
          have b1001 : w (8,6,4) ≤ 1 :=
            le_pair_1 (w (7,0,6)) (w (8,6,4)) 1 (rowB85 w h) (b994)
          have b1006 : w (6,6,7) ≤ 0 :=
            le_triple_2 (w (6,4,5)) (w (6,6,4)) (w (6,6,7)) 1 1 (rowB34 w h) (b997) (b636)
          have b1009 : 1 ≤ w (7,2,8) :=
            ge_triple_1 (w (5,6,6)) (w (7,2,8)) (w (8,6,4)) 0 1 (rowB86 w h) (b613) (b1001)
          have b1015 : 1 ≤ w (10,4,3) :=
            ge_triple_2 (w (5,7,4)) (w (6,6,7)) (w (10,4,3)) 1 0 (rowB84 w h) (b821) (b1006)
          have b1017 : w (8,7,5) ≤ 1 :=
            le_pair_1 (w (7,2,8)) (w (8,7,5)) 1 (rowB87 w h) (b1009)
          have b1018 : w (6,10,5) ≤ 1 :=
            le_pair_0 (w (6,10,5)) (w (10,4,3)) 1 (rowB83 w h) (b1015)
          have b1026 : 1 ≤ w (7,2,5) :=
            ge_triple_1 (w (5,5,6)) (w (7,2,5)) (w (8,7,5)) 0 1 (rowB27 w h) (b198) (b1017)
          have b1027 : 1 ≤ w (10,4,5) :=
            ge_triple_2 (w (5,5,6)) (w (6,10,5)) (w (10,4,5)) 0 1 (rowB20 w h) (b198) (b1018)
          have b1032 : w (8,7,2) ≤ 1 :=
            le_pair_1 (w (7,2,5)) (w (8,7,2)) 1 (rowB88 w h) (b1026)
          have b1033 : w (6,10,3) ≤ 1 :=
            le_pair_0 (w (6,10,3)) (w (10,4,5)) 1 (rowB82 w h) (b1027)
          have b1037 : 1 ≤ w (6,2,4) :=
            ge_triple_0 (w (6,2,4)) (w (6,5,6)) (w (8,7,2)) 0 1 (rowB89 w h) (b209) (b1032)
          have b1038 : 1 ≤ w (6,4,3) :=
            ge_triple_0 (w (6,4,3)) (w (6,10,3)) (w (7,5,6)) 1 0 (rowB81 w h) (b1033) (b999)
          have b1043 : w (7,6,4) ≤ 1 :=
            le_pair_1 (w (6,2,4)) (w (7,6,4)) 1 (rowB90 w h) (b1037)
          have b1044 : w (6,4,6) ≤ 0 :=
            le_triple_1 (w (6,4,3)) (w (6,4,6)) (w (6,6,5)) 1 1 (rowB60 w h) (b1038) (b642)
          have b1048 : 1 ≤ w (5,6,6) :=
            ge_triple_0 (w (5,6,6)) (w (6,4,6)) (w (7,6,4)) 0 1 (rowB18 w h) (b1044) (b1043)
          exact bounds_conflict (w (5,6,6)) 1 0 (b1048) (b613) (by decide)
  ·
    have b1052 : 1 ≤ w (6,5,6) := le_of_eq p1051.symm
    have b1054 : w (6,5,4) ≤ 0 :=
      le_triple_1 (w (5,6,5)) (w (6,5,4)) (w (6,5,6)) 1 1 (rowB1 w h) (b192) (b1052)
    have b1055 : w (6,4,4) ≤ 1 :=
      le_triple_0 (w (6,4,4)) (w (6,5,6)) (w (6,7,4)) 1 0 (rowB3 w h) (b1052) ((h.bound (6,7,4) (by decide)).1)
    have b1058 : w (6,6,4) ≤ 1 :=
      le_triple_2 (w (6,3,4)) (w (6,5,6)) (w (6,6,4)) 0 1 (rowB32 w h) ((h.bound (6,3,4) (by decide)).1) (b1052)
    rcases split01 (w (5,6,4)) ((h.bound (5,6,4) (by decide)).1) (b194) with p1067 | p1369
    ·
      have b1069 : w (5,6,4) ≤ 0 := le_of_eq p1067
      have b1070 : 1 ≤ w (5,6,6) :=
        ge_triple_1 (w (5,6,4)) (w (5,6,6)) (w (6,5,5)) 0 1 (rowB0 w h) (b1069) (b190)
      have b1071 : 1 ≤ w (7,6,6) :=
        ge_triple_2 (w (5,6,4)) (w (6,4,4)) (w (7,6,6)) 0 1 (rowB2 w h) (b1069) (b1055)
      have b1072 : w (6,4,6) ≤ 1 :=
        le_triple_1 (w (5,6,6)) (w (6,4,6)) (w (7,6,4)) 1 0 (rowB18 w h) (b1070) ((h.bound (7,6,4) (by decide)).1)
      have b1073 : w (7,6,4) ≤ 1 :=
        le_triple_2 (w (5,6,6)) (w (6,4,6)) (w (7,6,4)) 1 0 (rowB18 w h) (b1070) ((h.bound (6,4,6) (by decide)).1)
      have b1081 : w (6,2,6) ≤ 1 :=
        le_pair_0 (w (6,2,6)) (w (7,6,6)) 1 (rowB30 w h) (b1071)
      have b1083 : 1 ≤ w (6,7,6) :=
        ge_triple_2 (w (6,4,6)) (w (6,5,4)) (w (6,7,6)) 1 0 (rowB17 w h) (b1072) (b1054)
      have b1084 : 1 ≤ w (8,7,8) :=
        ge_triple_2 (w (6,2,6)) (w (6,5,4)) (w (8,7,8)) 1 0 (rowB29 w h) (b1081) (b1054)
      have b1086 : w (7,4,5) ≤ 1 :=
        le_triple_2 (w (6,7,0)) (w (6,7,6)) (w (7,4,5)) 0 1 (rowB16 w h) ((h.bound (6,7,0) (by decide)).1) (b1083)
      have b1087 : w (7,2,5) ≤ 1 :=
        le_pair_0 (w (7,2,5)) (w (8,7,8)) 1 (rowB28 w h) (b1084)
      have b1088 : 1 ≤ w (6,7,5) :=
        ge_triple_1 (w (5,5,6)) (w (6,7,5)) (w (7,4,5)) 0 1 (rowB15 w h) (b198) (b1086)
      have b1089 : 1 ≤ w (8,7,5) :=
        ge_triple_2 (w (5,5,6)) (w (7,2,5)) (w (8,7,5)) 0 1 (rowB27 w h) (b198) (b1087)
      have b1090 : w (7,4,4) ≤ 1 :=
        le_triple_1 (w (6,7,5)) (w (7,4,4)) (w (7,4,10)) 1 0 (rowB14 w h) (b1088) ((h.bound (7,4,10) (by decide)).1)
      have b1093 : w (7,2,2) ≤ 1 :=
        le_pair_0 (w (7,2,2)) (w (8,7,5)) 1 (rowB26 w h) (b1089)
      have b1094 : 1 ≤ w (6,6,6) :=
        ge_triple_1 (w (5,6,4)) (w (6,6,6)) (w (7,4,4)) 0 1 (rowB13 w h) (b1069) (b1090)
      have b1095 : 1 ≤ w (8,6,6) :=
        ge_triple_2 (w (5,6,4)) (w (7,2,2)) (w (8,6,6)) 0 1 (rowB25 w h) (b1069) (b1093)
      have b1096 : w (6,4,5) ≤ 1 :=
        le_triple_0 (w (6,4,5)) (w (6,6,3)) (w (6,6,6)) 0 1 (rowB12 w h) ((h.bound (6,6,3) (by decide)).1) (b1094)
      have b1099 : w (7,0,4) ≤ 1 :=
        le_pair_0 (w (7,0,4)) (w (8,6,6)) 1 (rowB24 w h) (b1095)
      have b1100 : 1 ≤ w (6,6,5) :=
        ge_triple_2 (w (5,5,6)) (w (6,4,5)) (w (6,6,5)) 0 1 (rowB11 w h) (b198) (b1096)
      rcases split01 (w (5,7,4)) ((h.bound (5,7,4) (by decide)).1) (b206) with p1103 | p1204
      ·
        have b1105 : w (5,7,4) ≤ 0 := le_of_eq p1103
        rcases split01 (w (7,4,4)) ((h.bound (7,4,4) (by decide)).1) (b1090) with p1112 | p1154
        ·
          have b1114 : w (7,4,4) ≤ 0 := le_of_eq p1112
          have b1115 : 2 ≤ w (6,6,6) :=
            ge_triple_1 (w (5,6,4)) (w (6,6,6)) (w (7,4,4)) 0 0 (rowB13 w h) (b1069) (b1114)
          have b1117 : w (6,4,5) ≤ 0 :=
            le_triple_0 (w (6,4,5)) (w (6,6,3)) (w (6,6,6)) 0 2 (rowB12 w h) ((h.bound (6,6,3) (by decide)).1) (b1115)
          have b1118 : w (6,6,3) ≤ 0 :=
            le_triple_1 (w (6,4,5)) (w (6,6,3)) (w (6,6,6)) 0 2 (rowB12 w h) ((h.bound (6,4,5) (by decide)).1) (b1115)
          have b1120 : 2 ≤ w (6,6,5) :=
            ge_triple_2 (w (5,5,6)) (w (6,4,5)) (w (6,6,5)) 0 0 (rowB11 w h) (b198) (b1117)
          have b1123 : 1 ≤ w (6,0,3) :=
            ge_triple_0 (w (6,0,3)) (w (6,6,3)) (w (7,5,6)) 0 1 (rowB35 w h) (b1118) (b200)
          have b1127 : w (6,4,3) ≤ 0 :=
            le_triple_0 (w (6,4,3)) (w (6,4,6)) (w (6,6,5)) 0 2 (rowB60 w h) ((h.bound (6,4,6) (by decide)).1) (b1120)
          have b1131 : w (10,6,5) ≤ 1 :=
            le_pair_1 (w (6,0,3)) (w (10,6,5)) 1 (rowB36 w h) (b1123)
          have b1139 : 2 ≤ w (10,6,7) :=
            ge_triple_2 (w (5,7,4)) (w (6,4,3)) (w (10,6,7)) 0 0 (rowB76 w h) (b1105) (b1127)
          have b1143 : 1 ≤ w (6,0,5) :=
            ge_triple_1 (w (5,5,6)) (w (6,0,5)) (w (10,6,5)) 0 1 (rowB46 w h) (b198) (b1131)
          have b1152 : w (6,0,5) ≤ 0 :=
            le_pair_0 (w (6,0,5)) (w (10,6,7)) 2 (rowB71 w h) (b1139)
          exact bounds_conflict (w (6,0,5)) 1 0 (b1143) (b1152) (by decide)
        ·
          have b1155 : 1 ≤ w (7,4,4) := le_of_eq p1154.symm
          have b1158 : w (6,7,5) ≤ 1 :=
            le_triple_0 (w (6,7,5)) (w (7,4,4)) (w (7,4,10)) 1 0 (rowB14 w h) (b1155) ((h.bound (7,4,10) (by decide)).1)
          have b1162 : 1 ≤ w (7,4,5) :=
            ge_triple_2 (w (5,5,6)) (w (6,7,5)) (w (7,4,5)) 0 1 (rowB15 w h) (b198) (b1158)
          have b1166 : w (6,7,6) ≤ 1 :=
            le_triple_1 (w (6,7,0)) (w (6,7,6)) (w (7,4,5)) 0 1 (rowB16 w h) ((h.bound (6,7,0) (by decide)).1) (b1162)
          have b1169 : 1 ≤ w (6,4,6) :=
            ge_triple_0 (w (6,4,6)) (w (6,5,4)) (w (6,7,6)) 0 1 (rowB17 w h) (b1054) (b1166)
          have b1173 : w (7,6,4) ≤ 0 :=
            le_triple_2 (w (5,6,6)) (w (6,4,6)) (w (7,6,4)) 1 1 (rowB18 w h) (b1070) (b1169)
          have b1174 : w (6,4,3) ≤ 0 :=
            le_triple_0 (w (6,4,3)) (w (6,4,6)) (w (6,6,5)) 1 1 (rowB60 w h) (b1169) (b1100)
          have b1175 : w (6,6,5) ≤ 1 :=
            le_triple_2 (w (6,4,3)) (w (6,4,6)) (w (6,6,5)) 0 1 (rowB60 w h) ((h.bound (6,4,3) (by decide)).1) (b1169)
          have b1178 : 1 ≤ w (6,5,7) :=
            ge_triple_0 (w (6,5,7)) (w (7,0,4)) (w (7,6,4)) 1 0 (rowB7 w h) (b1099) (b1173)
          have b1180 : 2 ≤ w (10,6,7) :=
            ge_triple_2 (w (5,7,4)) (w (6,4,3)) (w (10,6,7)) 0 0 (rowB76 w h) (b1105) (b1174)
          have b1182 : 1 ≤ w (6,4,5) :=
            ge_triple_1 (w (5,5,6)) (w (6,4,5)) (w (6,6,5)) 0 1 (rowB11 w h) (b198) (b1175)
          have b1183 : w (7,5,4) ≤ 0 :=
            le_triple_2 (w (5,6,5)) (w (6,5,7)) (w (7,5,4)) 1 1 (rowB8 w h) (b192) (b1178)
          have b1186 : w (6,0,5) ≤ 0 :=
            le_pair_0 (w (6,0,5)) (w (10,6,7)) 2 (rowB71 w h) (b1180)
          have b1189 : w (6,6,7) ≤ 1 :=
            le_triple_2 (w (6,4,5)) (w (6,6,4)) (w (6,6,7)) 1 0 (rowB34 w h) (b1182) ((h.bound (6,6,4) (by decide)).1)
          have b1191 : 1 ≤ w (6,0,7) :=
            ge_triple_0 (w (6,0,7)) (w (6,6,7)) (w (7,5,4)) 1 0 (rowB62 w h) (b1189) (b1183)
          have b1194 : 2 ≤ w (10,6,5) :=
            ge_triple_2 (w (5,5,6)) (w (6,0,5)) (w (10,6,5)) 0 0 (rowB46 w h) (b198) (b1186)
          have b1202 : w (6,0,7) ≤ 0 :=
            le_pair_0 (w (6,0,7)) (w (10,6,5)) 2 (rowB63 w h) (b1194)
          exact bounds_conflict (w (6,0,7)) 1 0 (b1191) (b1202) (by decide)
      ·
        rcases split01 (w (7,4,4)) ((h.bound (7,4,4) (by decide)).1) (b1090) with p1214 | p1292
        ·
          have b1216 : w (7,4,4) ≤ 0 := le_of_eq p1214
          have b1217 : 2 ≤ w (6,6,6) :=
            ge_triple_1 (w (5,6,4)) (w (6,6,6)) (w (7,4,4)) 0 0 (rowB13 w h) (b1069) (b1216)
          have b1219 : w (6,4,5) ≤ 0 :=
            le_triple_0 (w (6,4,5)) (w (6,6,3)) (w (6,6,6)) 0 2 (rowB12 w h) ((h.bound (6,6,3) (by decide)).1) (b1217)
          have b1220 : w (6,6,3) ≤ 0 :=
            le_triple_1 (w (6,4,5)) (w (6,6,3)) (w (6,6,6)) 0 2 (rowB12 w h) ((h.bound (6,4,5) (by decide)).1) (b1217)
          have b1222 : 2 ≤ w (6,6,5) :=
            ge_triple_2 (w (5,5,6)) (w (6,4,5)) (w (6,6,5)) 0 0 (rowB11 w h) (b198) (b1219)
          have b1225 : 1 ≤ w (10,4,7) :=
            ge_triple_2 (w (5,7,6)) (w (6,6,3)) (w (10,4,7)) 1 0 (rowB22 w h) (b204) (b1220)
          have b1227 : w (6,4,4) ≤ 0 :=
            le_triple_0 (w (6,4,4)) (w (6,4,7)) (w (6,6,5)) 0 2 (rowB10 w h) ((h.bound (6,4,7) (by decide)).1) (b1222)
          have b1228 : w (6,4,7) ≤ 0 :=
            le_triple_1 (w (6,4,4)) (w (6,4,7)) (w (6,6,5)) 0 2 (rowB10 w h) ((h.bound (6,4,4) (by decide)).1) (b1222)
          have b1235 : w (6,10,5) ≤ 1 :=
            le_pair_0 (w (6,10,5)) (w (10,4,7)) 1 (rowB21 w h) (b1225)
          have b1237 : 2 ≤ w (7,6,6) :=
            ge_triple_2 (w (5,6,4)) (w (6,4,4)) (w (7,6,6)) 0 0 (rowB2 w h) (b1069) (b1227)
          have b1246 : 1 ≤ w (10,4,5) :=
            ge_triple_2 (w (5,5,6)) (w (6,10,5)) (w (10,4,5)) 0 1 (rowB20 w h) (b198) (b1235)
          have b1248 : w (6,2,6) ≤ 0 :=
            le_pair_0 (w (6,2,6)) (w (7,6,6)) 2 (rowB30 w h) (b1237)
          have b1252 : w (6,10,7) ≤ 1 :=
            le_pair_0 (w (6,10,7)) (w (10,4,5)) 1 (rowB19 w h) (b1246)
          have b1264 : 2 ≤ w (8,7,8) :=
            ge_triple_2 (w (6,2,6)) (w (6,5,4)) (w (8,7,8)) 0 0 (rowB29 w h) (b1248) (b1054)
          have b1267 : 1 ≤ w (7,5,4) :=
            ge_triple_2 (w (6,4,7)) (w (6,10,7)) (w (7,5,4)) 0 1 (rowB9 w h) (b1228) (b1252)
          have b1273 : w (7,2,5) ≤ 0 :=
            le_pair_0 (w (7,2,5)) (w (8,7,8)) 2 (rowB28 w h) (b1264)
          have b1274 : w (6,5,7) ≤ 0 :=
            le_triple_1 (w (5,6,5)) (w (6,5,7)) (w (7,5,4)) 1 1 (rowB8 w h) (b192) (b1267)
          have b1279 : 2 ≤ w (8,7,5) :=
            ge_triple_2 (w (5,5,6)) (w (7,2,5)) (w (8,7,5)) 0 0 (rowB27 w h) (b198) (b1273)
          have b1280 : 1 ≤ w (7,0,4) :=
            ge_triple_1 (w (6,5,7)) (w (7,0,4)) (w (7,6,4)) 0 1 (rowB7 w h) (b1274) (b1073)
          have b1283 : w (7,2,2) ≤ 0 :=
            le_pair_0 (w (7,2,2)) (w (8,7,5)) 2 (rowB26 w h) (b1279)
          have b1285 : w (8,6,6) ≤ 1 :=
            le_pair_1 (w (7,0,4)) (w (8,6,6)) 1 (rowB24 w h) (b1280)
          have b1289 : 1 ≤ w (5,6,4) :=
            ge_triple_0 (w (5,6,4)) (w (7,2,2)) (w (8,6,6)) 0 1 (rowB25 w h) (b1283) (b1285)
          exact bounds_conflict (w (5,6,4)) 1 0 (b1289) (b1069) (by decide)
        ·
          have b1293 : 1 ≤ w (7,4,4) := le_of_eq p1292.symm
          have b1296 : w (6,7,5) ≤ 1 :=
            le_triple_0 (w (6,7,5)) (w (7,4,4)) (w (7,4,10)) 1 0 (rowB14 w h) (b1293) ((h.bound (7,4,10) (by decide)).1)
          have b1300 : 1 ≤ w (7,4,5) :=
            ge_triple_2 (w (5,5,6)) (w (6,7,5)) (w (7,4,5)) 0 1 (rowB15 w h) (b198) (b1296)
          have b1304 : w (6,7,6) ≤ 1 :=
            le_triple_1 (w (6,7,0)) (w (6,7,6)) (w (7,4,5)) 0 1 (rowB16 w h) ((h.bound (6,7,0) (by decide)).1) (b1300)
          have b1307 : 1 ≤ w (6,4,6) :=
            ge_triple_0 (w (6,4,6)) (w (6,5,4)) (w (6,7,6)) 0 1 (rowB17 w h) (b1054) (b1304)
          have b1310 : w (7,6,4) ≤ 0 :=
            le_triple_2 (w (5,6,6)) (w (6,4,6)) (w (7,6,4)) 1 1 (rowB18 w h) (b1070) (b1307)
          have b1312 : w (6,6,5) ≤ 1 :=
            le_triple_2 (w (6,4,3)) (w (6,4,6)) (w (6,6,5)) 0 1 (rowB60 w h) ((h.bound (6,4,3) (by decide)).1) (b1307)
          have b1313 : 1 ≤ w (6,5,7) :=
            ge_triple_0 (w (6,5,7)) (w (7,0,4)) (w (7,6,4)) 1 0 (rowB7 w h) (b1099) (b1310)
          have b1314 : 1 ≤ w (7,0,4) :=
            ge_triple_1 (w (6,5,7)) (w (7,0,4)) (w (7,6,4)) 1 0 (rowB7 w h) (b201) (b1310)
          have b1317 : 1 ≤ w (6,4,5) :=
            ge_triple_1 (w (5,5,6)) (w (6,4,5)) (w (6,6,5)) 0 1 (rowB11 w h) (b198) (b1312)
          have b1318 : w (7,5,4) ≤ 0 :=
            le_triple_2 (w (5,6,5)) (w (6,5,7)) (w (7,5,4)) 1 1 (rowB8 w h) (b192) (b1313)
          have b1320 : w (8,6,6) ≤ 1 :=
            le_pair_1 (w (7,0,4)) (w (8,6,6)) 1 (rowB24 w h) (b1314)
          have b1323 : w (6,6,3) ≤ 0 :=
            le_triple_1 (w (6,4,5)) (w (6,6,3)) (w (6,6,6)) 1 1 (rowB12 w h) (b1317) (b1094)
          have b1326 : 1 ≤ w (7,2,2) :=
            ge_triple_1 (w (5,6,4)) (w (7,2,2)) (w (8,6,6)) 0 1 (rowB25 w h) (b1069) (b1320)
          have b1329 : 1 ≤ w (10,4,7) :=
            ge_triple_2 (w (5,7,6)) (w (6,6,3)) (w (10,4,7)) 1 0 (rowB22 w h) (b204) (b1323)
          have b1333 : w (8,7,5) ≤ 1 :=
            le_pair_1 (w (7,2,2)) (w (8,7,5)) 1 (rowB26 w h) (b1326)
          have b1336 : w (6,10,5) ≤ 1 :=
            le_pair_0 (w (6,10,5)) (w (10,4,7)) 1 (rowB21 w h) (b1329)
          have b1341 : 1 ≤ w (7,2,5) :=
            ge_triple_1 (w (5,5,6)) (w (7,2,5)) (w (8,7,5)) 0 1 (rowB27 w h) (b198) (b1333)
          have b1343 : 1 ≤ w (10,4,5) :=
            ge_triple_2 (w (5,5,6)) (w (6,10,5)) (w (10,4,5)) 0 1 (rowB20 w h) (b198) (b1336)
          have b1349 : w (8,7,8) ≤ 1 :=
            le_pair_1 (w (7,2,5)) (w (8,7,8)) 1 (rowB28 w h) (b1341)
          have b1350 : w (6,10,7) ≤ 1 :=
            le_pair_0 (w (6,10,7)) (w (10,4,5)) 1 (rowB19 w h) (b1343)
          have b1354 : 1 ≤ w (6,2,6) :=
            ge_triple_0 (w (6,2,6)) (w (6,5,4)) (w (8,7,8)) 0 1 (rowB29 w h) (b1054) (b1349)
          have b1355 : 1 ≤ w (6,4,7) :=
            ge_triple_0 (w (6,4,7)) (w (6,10,7)) (w (7,5,4)) 1 0 (rowB9 w h) (b1350) (b1318)
          have b1361 : w (7,6,6) ≤ 1 :=
            le_pair_1 (w (6,2,6)) (w (7,6,6)) 1 (rowB30 w h) (b1354)
          have b1362 : w (6,4,4) ≤ 0 :=
            le_triple_0 (w (6,4,4)) (w (6,4,7)) (w (6,6,5)) 1 1 (rowB10 w h) (b1355) (b1100)
          have b1366 : 1 ≤ w (5,6,4) :=
            ge_triple_0 (w (5,6,4)) (w (6,4,4)) (w (7,6,6)) 0 1 (rowB2 w h) (b1362) (b1361)
          exact bounds_conflict (w (5,6,4)) 1 0 (b1366) (b1069) (by decide)
    ·
      have b1370 : 1 ≤ w (5,6,4) := le_of_eq p1369.symm
      have b1371 : w (5,6,4) ≤ 1 := le_of_eq p1369
      have b1372 : w (5,6,6) ≤ 0 :=
        le_triple_1 (w (5,6,4)) (w (5,6,6)) (w (6,5,5)) 1 1 (rowB0 w h) (b1370) (b189)
      have b1374 : w (6,6,6) ≤ 1 :=
        le_triple_1 (w (5,6,4)) (w (6,6,6)) (w (7,4,4)) 1 0 (rowB13 w h) (b1370) ((h.bound (7,4,4) (by decide)).1)
      have b1375 : w (7,4,4) ≤ 1 :=
        le_triple_2 (w (5,6,4)) (w (6,6,6)) (w (7,4,4)) 1 0 (rowB13 w h) (b1370) ((h.bound (6,6,6) (by decide)).1)
      have b1382 : 1 ≤ w (7,4,6) :=
        ge_triple_2 (w (5,6,6)) (w (6,6,4)) (w (7,4,6)) 0 1 (rowB33 w h) (b1372) (b1058)
      have b1383 : 1 ≤ w (6,3,6) :=
        ge_triple_0 (w (6,3,6)) (w (6,5,4)) (w (6,6,6)) 0 1 (rowB37 w h) (b1054) (b1374)
      have b1385 : w (6,7,5) ≤ 1 :=
        le_triple_0 (w (6,7,5)) (w (7,4,0)) (w (7,4,6)) 0 1 (rowB61 w h) ((h.bound (7,4,0) (by decide)).1) (b1382)
      have b1387 : w (6,8,6) ≤ 1 :=
        le_pair_0 (w (6,8,6)) (w (7,4,6)) 1 (rowB70 w h) (b1382)
      have b1389 : w (7,6,5) ≤ 1 :=
        le_triple_2 (w (6,3,0)) (w (6,3,6)) (w (7,6,5)) 0 1 (rowB59 w h) ((h.bound (6,3,0) (by decide)).1) (b1383)
      have b1390 : 1 ≤ w (7,4,5) :=
        ge_triple_2 (w (5,5,6)) (w (6,7,5)) (w (7,4,5)) 0 1 (rowB15 w h) (b198) (b1385)
      have b1391 : 1 ≤ w (8,3,8) :=
        ge_triple_2 (w (6,5,4)) (w (6,8,6)) (w (8,3,8)) 0 1 (rowB69 w h) (b1054) (b1387)
      have b1392 : 1 ≤ w (6,3,5) :=
        ge_triple_1 (w (5,5,6)) (w (6,3,5)) (w (7,6,5)) 0 1 (rowB4 w h) (b198) (b1389)
      have b1394 : w (6,7,6) ≤ 1 :=
        le_triple_1 (w (6,7,0)) (w (6,7,6)) (w (7,4,5)) 0 1 (rowB16 w h) ((h.bound (6,7,0) (by decide)).1) (b1390)
      have b1396 : w (7,8,5) ≤ 1 :=
        le_pair_0 (w (7,8,5)) (w (8,3,8)) 1 (rowB68 w h) (b1391)
      have b1398 : w (7,6,7) ≤ 1 :=
        le_triple_1 (w (6,3,5)) (w (7,6,7)) (w (9,7,0)) 1 0 (rowB75 w h) (b1392) ((h.bound (9,7,0) (by decide)).1)
      have b1400 : 1 ≤ w (6,4,6) :=
        ge_triple_0 (w (6,4,6)) (w (6,5,4)) (w (6,7,6)) 0 1 (rowB17 w h) (b1054) (b1394)
      have b1401 : 1 ≤ w (8,3,5) :=
        ge_triple_2 (w (5,5,6)) (w (7,8,5)) (w (8,3,5)) 0 1 (rowB42 w h) (b198) (b1396)
      have b1402 : 1 ≤ w (6,1,6) :=
        ge_triple_0 (w (6,1,6)) (w (6,5,4)) (w (7,6,7)) 0 1 (rowB74 w h) (b1054) (b1398)
      have b1405 : w (6,6,5) ≤ 1 :=
        le_triple_2 (w (6,4,3)) (w (6,4,6)) (w (6,6,5)) 0 1 (rowB60 w h) ((h.bound (6,4,3) (by decide)).1) (b1400)
      have b1406 : w (7,8,2) ≤ 1 :=
        le_pair_0 (w (7,8,2)) (w (8,3,5)) 1 (rowB67 w h) (b1401)
      have b1407 : w (10,6,4) ≤ 1 :=
        le_pair_1 (w (6,1,6)) (w (10,6,4)) 1 (rowB73 w h) (b1402)
      have b1408 : 1 ≤ w (6,4,5) :=
        ge_triple_1 (w (5,5,6)) (w (6,4,5)) (w (6,6,5)) 0 1 (rowB11 w h) (b198) (b1405)
      have b1409 : 1 ≤ w (8,4,6) :=
        ge_triple_2 (w (5,6,6)) (w (7,8,2)) (w (8,4,6)) 0 1 (rowB66 w h) (b1372) (b1406)
      have b1410 : 1 ≤ w (7,0,10) :=
        ge_triple_1 (w (5,6,6)) (w (7,0,10)) (w (10,6,4)) 0 1 (rowB72 w h) (b1372) (b1407)
      have b1413 : w (7,10,4) ≤ 1 :=
        le_pair_0 (w (7,10,4)) (w (8,4,6)) 1 (rowB65 w h) (b1409)
      have b1414 : w (10,3,1) ≤ 1 :=
        le_pair_1 (w (7,0,10)) (w (10,3,1)) 1 (rowB78 w h) (b1410)
      rcases split01 (w (5,7,4)) ((h.bound (5,7,4) (by decide)).1) (b206) with p1415 | p1478
      ·
        have b1417 : w (5,7,4) ≤ 0 := le_of_eq p1415
        have b1420 : 1 ≤ w (7,6,7) :=
          ge_triple_1 (w (5,7,4)) (w (7,6,7)) (w (10,3,1)) 0 1 (rowB79 w h) (b1417) (b1414)
        have b1425 : w (6,3,5) ≤ 1 :=
          le_triple_0 (w (6,3,5)) (w (7,6,7)) (w (9,7,0)) 1 0 (rowB75 w h) (b1420) ((h.bound (9,7,0) (by decide)).1)
        have b1430 : 1 ≤ w (7,6,5) :=
          ge_triple_2 (w (5,5,6)) (w (6,3,5)) (w (7,6,5)) 0 1 (rowB4 w h) (b198) (b1425)
        have b1437 : w (6,3,6) ≤ 1 :=
          le_triple_1 (w (6,3,0)) (w (6,3,6)) (w (7,6,5)) 0 1 (rowB59 w h) ((h.bound (6,3,0) (by decide)).1) (b1430)
        have b1440 : 1 ≤ w (6,6,6) :=
          ge_triple_2 (w (6,3,6)) (w (6,5,4)) (w (6,6,6)) 1 0 (rowB37 w h) (b1437) (b1054)
        have b1441 : w (6,4,5) ≤ 1 :=
          le_triple_0 (w (6,4,5)) (w (6,6,3)) (w (6,6,6)) 0 1 (rowB12 w h) ((h.bound (6,6,3) (by decide)).1) (b1440)
        have b1442 : w (6,6,3) ≤ 0 :=
          le_triple_1 (w (6,4,5)) (w (6,6,3)) (w (6,6,6)) 1 1 (rowB12 w h) (b1408) (b1440)
        have b1444 : 1 ≤ w (6,6,5) :=
          ge_triple_2 (w (5,5,6)) (w (6,4,5)) (w (6,6,5)) 0 1 (rowB11 w h) (b198) (b1441)
        have b1446 : 1 ≤ w (6,0,3) :=
          ge_triple_0 (w (6,0,3)) (w (6,6,3)) (w (7,5,6)) 0 1 (rowB35 w h) (b1442) (b200)
        have b1452 : w (6,4,3) ≤ 0 :=
          le_triple_0 (w (6,4,3)) (w (6,4,6)) (w (6,6,5)) 1 1 (rowB60 w h) (b1400) (b1444)
        have b1454 : w (10,6,5) ≤ 1 :=
          le_pair_1 (w (6,0,3)) (w (10,6,5)) 1 (rowB36 w h) (b1446)
        have b1464 : 2 ≤ w (10,6,7) :=
          ge_triple_2 (w (5,7,4)) (w (6,4,3)) (w (10,6,7)) 0 0 (rowB76 w h) (b1417) (b1452)
        have b1467 : 1 ≤ w (6,0,5) :=
          ge_triple_1 (w (5,5,6)) (w (6,0,5)) (w (10,6,5)) 0 1 (rowB46 w h) (b198) (b1454)
        have b1476 : w (6,0,5) ≤ 0 :=
          le_pair_0 (w (6,0,5)) (w (10,6,7)) 2 (rowB71 w h) (b1464)
        exact bounds_conflict (w (6,0,5)) 1 0 (b1467) (b1476) (by decide)
      ·
        have b1480 : w (5,7,4) ≤ 1 := le_of_eq p1478
        rcases split01 (w (7,4,4)) ((h.bound (7,4,4) (by decide)).1) (b1375) with p1484 | p1552
        ·
          have b1486 : w (7,4,4) ≤ 0 := le_of_eq p1484
          have b1487 : 1 ≤ w (6,6,6) :=
            ge_triple_1 (w (5,6,4)) (w (6,6,6)) (w (7,4,4)) 1 0 (rowB13 w h) (b1371) (b1486)
          have b1489 : 1 ≤ w (6,5,7) :=
            ge_triple_0 (w (6,5,7)) (w (7,4,4)) (w (7,10,4)) 0 1 (rowB64 w h) (b1486) (b1413)
          have b1491 : w (6,4,5) ≤ 1 :=
            le_triple_0 (w (6,4,5)) (w (6,6,3)) (w (6,6,6)) 0 1 (rowB12 w h) ((h.bound (6,6,3) (by decide)).1) (b1487)
          have b1495 : w (7,5,4) ≤ 0 :=
            le_triple_2 (w (5,6,5)) (w (6,5,7)) (w (7,5,4)) 1 1 (rowB8 w h) (b192) (b1489)
          have b1497 : 1 ≤ w (6,6,5) :=
            ge_triple_2 (w (5,5,6)) (w (6,4,5)) (w (6,6,5)) 0 1 (rowB11 w h) (b198) (b1491)
          have b1503 : w (6,4,3) ≤ 0 :=
            le_triple_0 (w (6,4,3)) (w (6,4,6)) (w (6,6,5)) 1 1 (rowB60 w h) (b1400) (b1497)
          have b1504 : w (6,4,6) ≤ 1 :=
            le_triple_1 (w (6,4,3)) (w (6,4,6)) (w (6,6,5)) 0 1 (rowB60 w h) ((h.bound (6,4,3) (by decide)).1) (b1497)
          have b1509 : 1 ≤ w (10,6,7) :=
            ge_triple_2 (w (5,7,4)) (w (6,4,3)) (w (10,6,7)) 1 0 (rowB76 w h) (b1480) (b1503)
          have b1511 : 1 ≤ w (6,7,6) :=
            ge_triple_2 (w (6,4,6)) (w (6,5,4)) (w (6,7,6)) 1 0 (rowB17 w h) (b1504) (b1054)
          have b1518 : w (6,0,5) ≤ 1 :=
            le_pair_0 (w (6,0,5)) (w (10,6,7)) 1 (rowB71 w h) (b1509)
          have b1521 : w (7,4,5) ≤ 1 :=
            le_triple_2 (w (6,7,0)) (w (6,7,6)) (w (7,4,5)) 0 1 (rowB16 w h) ((h.bound (6,7,0) (by decide)).1) (b1511)
          have b1524 : 1 ≤ w (10,6,5) :=
            ge_triple_2 (w (5,5,6)) (w (6,0,5)) (w (10,6,5)) 0 1 (rowB46 w h) (b198) (b1518)
          have b1529 : 1 ≤ w (6,7,5) :=
            ge_triple_1 (w (5,5,6)) (w (6,7,5)) (w (7,4,5)) 0 1 (rowB15 w h) (b198) (b1521)
          have b1532 : w (6,0,7) ≤ 1 :=
            le_pair_0 (w (6,0,7)) (w (10,6,5)) 1 (rowB63 w h) (b1524)
          have b1538 : w (7,4,6) ≤ 1 :=
            le_triple_2 (w (6,7,5)) (w (7,4,0)) (w (7,4,6)) 1 0 (rowB61 w h) (b1529) ((h.bound (7,4,0) (by decide)).1)
          have b1540 : 1 ≤ w (6,6,7) :=
            ge_triple_1 (w (6,0,7)) (w (6,6,7)) (w (7,5,4)) 1 0 (rowB62 w h) (b1532) (b1495)
          have b1546 : 1 ≤ w (6,6,4) :=
            ge_triple_1 (w (5,6,6)) (w (6,6,4)) (w (7,4,6)) 0 1 (rowB33 w h) (b1372) (b1538)
          have b1549 : w (6,4,5) ≤ 0 :=
            le_triple_0 (w (6,4,5)) (w (6,6,4)) (w (6,6,7)) 1 1 (rowB34 w h) (b1546) (b1540)
          exact bounds_conflict (w (6,4,5)) 1 0 (b1408) (b1549) (by decide)
        ·
          have b1553 : 1 ≤ w (7,4,4) := le_of_eq p1552.symm
          have b1555 : w (6,6,6) ≤ 0 :=
            le_triple_1 (w (5,6,4)) (w (6,6,6)) (w (7,4,4)) 1 1 (rowB13 w h) (b1370) (b1553)
          have b1557 : 2 ≤ w (6,3,6) :=
            ge_triple_0 (w (6,3,6)) (w (6,5,4)) (w (6,6,6)) 0 0 (rowB37 w h) (b1054) (b1555)
          have b1559 : w (7,6,5) ≤ 0 :=
            le_triple_2 (w (6,3,0)) (w (6,3,6)) (w (7,6,5)) 0 2 (rowB59 w h) ((h.bound (6,3,0) (by decide)).1) (b1557)
          have b1560 : 2 ≤ w (6,3,5) :=
            ge_triple_1 (w (5,5,6)) (w (6,3,5)) (w (7,6,5)) 0 0 (rowB4 w h) (b198) (b1559)
          have b1564 : w (7,6,7) ≤ 0 :=
            le_triple_1 (w (6,3,5)) (w (7,6,7)) (w (9,7,0)) 2 0 (rowB75 w h) (b1560) ((h.bound (9,7,0) (by decide)).1)
          have b1567 : 2 ≤ w (6,1,6) :=
            ge_triple_0 (w (6,1,6)) (w (6,5,4)) (w (7,6,7)) 0 0 (rowB74 w h) (b1054) (b1564)
          have b1568 : 1 ≤ w (10,3,1) :=
            ge_triple_2 (w (5,7,4)) (w (7,6,7)) (w (10,3,1)) 1 0 (rowB79 w h) (b1480) (b1564)
          have b1569 : w (10,6,4) ≤ 0 :=
            le_pair_1 (w (6,1,6)) (w (10,6,4)) 2 (rowB73 w h) (b1567)
          have b1570 : w (7,0,10) ≤ 1 :=
            le_pair_0 (w (7,0,10)) (w (10,3,1)) 1 (rowB78 w h) (b1568)
          have b1571 : 1 ≤ w (5,6,6) :=
            ge_triple_0 (w (5,6,6)) (w (7,0,10)) (w (10,6,4)) 1 0 (rowB72 w h) (b1570) (b1569)
          exact bounds_conflict (w (5,6,6)) 1 0 (b1571) (b1372) (by decide)

#print axioms no_frame_caseB
end BinaryOnePR
