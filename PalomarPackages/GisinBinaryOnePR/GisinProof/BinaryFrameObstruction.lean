module
public import GisinProof.BinaryFrameCaseA
public import GisinProof.BinaryFrameCaseB
@[expose] public section

namespace BinaryOnePR

/-- No assignment of twice-marginals in {0,1,2} can obey the finite
orthogonal-pair and orthogonal-basis laws on the bounded box of rays. -/
theorem no_frame (w : Ray3 → ℤ) (h : FrameLaws w) : False := by
  have h1 := h.bound e1 (by decide)
  have h2 := h.bound e2 (by decide)
  have h3 := h.bound e3 (by decide)
  have ht := h.triple e1 e2 e3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hs :
      w e1=2 ∨ w e2=2 ∨ w e3=2 ∨
      (w e1=1 ∧ w e2=1) ∨ (w e2=1 ∧ w e3=1) ∨ (w e3=1 ∧ w e1=1) := by
    omega
  rcases hs with he | he | he | he | he | he
  · exact no_frame_caseA w h he
  · exact no_frame_caseA (fun v => w (rot (rot v))) (frame_rot (frame_rot h)) he
  · exact no_frame_caseA (fun v => w (rot v)) (frame_rot h) he
  · exact no_frame_caseB w h he.1 he.2
  · exact no_frame_caseB (fun v => w (rot (rot v))) (frame_rot (frame_rot h)) he.1 he.2
  · exact no_frame_caseB (fun v => w (rot v)) (frame_rot h) he.1 he.2

#print axioms no_frame
end BinaryOnePR
