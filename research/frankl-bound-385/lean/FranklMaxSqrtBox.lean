import FranklMaxScalarReflect
namespace FranklMaxCert
namespace QBox
/-- These are only witnesses. Check the original rational squares before trusting them. -/
def sqrtIdx (D:ℕ)(a:ℚ):ℕ:=(⌊a*(D:ℚ)^2⌋.toNat).sqrt
def sqrtQ (D:ℕ)(X:QBox):Option QBox:=
  let l:ℚ:=(sqrtIdx D X.lo:ℚ)/D
  let h:ℚ:=((sqrtIdx D X.hi:ℚ)+1)/D
  if (l=0 ∨ l^2≤X.lo) ∧ 0≤h ∧ X.hi≤h^2 then some ⟨l,h⟩ else none
theorem sqrtQ_sound {D:ℕ}{x:ℝ}{X Y:QBox}(hx:X.Mem x)(hc:sqrtQ D X=some Y):
    Y.Mem (Real.sqrt x):=by
  let l:ℚ:=(sqrtIdx D X.lo:ℚ)/D
  let h:ℚ:=((sqrtIdx D X.hi:ℚ)+1)/D
  change (if (l=0 ∨ l^2≤X.lo) ∧ 0≤h ∧ X.hi≤h^2 then some ⟨l,h⟩ else none)=some Y at hc
  split at hc
  · rename_i ha
    injection hc with hh
    subst Y;constructor
    · rcases ha.1 with hh|hh
      · change (l:ℝ)≤_;rw [hh];exact_mod_cast Real.sqrt_nonneg x
      · have hs:(l:ℝ)^2≤(X.lo:ℝ):=by exact_mod_cast hh
        exact Real.le_sqrt_of_sq_le (le_trans hs hx.1)
    · have hs:(X.hi:ℝ)≤(h:ℝ)^2:=by exact_mod_cast ha.2.2
      exact Real.sqrt_le_iff.mpr ⟨by exact_mod_cast ha.2.1,hx.2.trans hs⟩
  · contradiction
#print axioms sqrtQ_sound
end QBox
end FranklMaxCert
