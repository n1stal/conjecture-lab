import FranklMaxLogReduction
import Mathlib.Data.Rat.Cast.Order
namespace FranklMaxCert
set_option maxHeartbeats 800000
set_option maxRecDepth 20000
structure QBox where
  lo : ℚ
  hi : ℚ
  deriving Repr, DecidableEq
namespace QBox

def Mem (X:QBox) (x:ℝ):Prop:= (X.lo:ℝ)≤x ∧ x≤(X.hi:ℝ)
def exactQ (a:ℚ):QBox:=⟨a,a⟩
def plus (X Y:QBox):QBox:=⟨X.lo+Y.lo,X.hi+Y.hi⟩
def negQ (X:QBox):QBox:=⟨-X.hi,-X.lo⟩
def times (X Y:QBox):QBox:=⟨min (min (X.lo*Y.lo) (X.lo*Y.hi)) (min (X.hi*Y.lo) (X.hi*Y.hi)),
 max (max (X.lo*Y.lo) (X.lo*Y.hi)) (max (X.hi*Y.lo) (X.hi*Y.hi))⟩
def invQ (X:QBox):QBox:=⟨X.hi⁻¹,X.lo⁻¹⟩
def sqQ (X:QBox):QBox:=⟨if 0≤X.lo then X.lo^2 else if X.hi≤0 then X.hi^2 else 0,max (X.lo^2) (X.hi^2)⟩

theorem mem_exactQ (a:ℚ): (exactQ a).Mem (a:ℝ):=⟨le_refl _,le_refl _⟩
theorem mem_plus {X Y:QBox} {x y:ℝ} (h:X.Mem x) (k:Y.Mem y):(plus X Y).Mem (x+y):=by
  unfold Mem plus; push_cast; exact ⟨add_le_add h.1 k.1,add_le_add h.2 k.2⟩
theorem mem_negQ {X:QBox} {x:ℝ} (h:X.Mem x):(negQ X).Mem (-x):=by
  unfold Mem negQ;push_cast;exact ⟨neg_le_neg h.2,neg_le_neg h.1⟩

theorem scale_corners (a b c x:ℝ) (ha:a≤x) (hb:x≤b):
    min (c*a) (c*b) ≤ c*x ∧ c*x≤max (c*a) (c*b) := by
  rcases le_total 0 c with hc|hc
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left ha hc), (mul_le_mul_of_nonneg_left hb hc).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hb hc),(mul_le_mul_of_nonpos_left ha hc).trans (le_max_left _ _)⟩

theorem mem_times {X Y:QBox} {x y:ℝ} (h:X.Mem x) (k:Y.Mem y):(times X Y).Mem (x*y):=by
  unfold Mem times; push_cast
  have h0:=scale_corners Y.lo Y.hi X.lo y k.1 k.2
  have h1:=scale_corners Y.lo Y.hi X.hi y k.1 k.2
  have h2:=scale_corners X.lo X.hi y x h.1 h.2
  rw [mul_comm y] at h2
  rw [mul_comm y] at h2
  rw [mul_comm y] at h2
  constructor
  · exact (min_le_min h0.1 h1.1).trans h2.1
  · exact h2.2.trans (max_le_max h0.2 h1.2)

theorem mem_invQ {X:QBox} {x:ℝ} (h:X.Mem x) (hz:0<X.lo ∨ X.hi<0):(invQ X).Mem x⁻¹:=by
  unfold Mem invQ;push_cast
  rcases hz with hpos|hneg
  · have hl:0<(X.lo:ℝ):=by exact_mod_cast hpos
    have hx:=hl.trans_le h.1
    exact ⟨(inv_le_inv₀ (hx.trans_le h.2) hx).2 h.2,(inv_le_inv₀ hx hl).2 h.1⟩
  · have hu:(X.hi:ℝ)<0:=by exact_mod_cast hneg
    have hx:=h.2.trans_lt hu
    exact ⟨(inv_le_inv_of_neg hu hx).2 h.2,(inv_le_inv_of_neg hx (h.1.trans_lt hx)).2 h.1⟩

theorem mem_sqQ {X:QBox} {x:ℝ} (h:X.Mem x):(sqQ X).Mem (x^2):=by
  have la:=h.1
  have lb:=h.2
  have hup:x^2≤max ((X.lo:ℝ)^2) ((X.hi:ℝ)^2):=by
    rcases le_total 0 x with hpos|hneg
    · apply le_trans _ (le_max_right _ _)
      nlinarith only [mul_nonneg (sub_nonneg.mpr lb) (add_nonneg hpos (hpos.trans lb))]
    · apply le_trans _ (le_max_left _ _)
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr la) (add_nonpos hneg (la.trans hneg))]
  by_cases hpos:0≤X.lo
  · have hl:0≤(X.lo:ℝ):=by exact_mod_cast hpos
    simp [Mem,sqQ,hpos]; exact ⟨by nlinarith only [mul_nonneg (sub_nonneg.mpr la) (add_nonneg hl (hl.trans la))],(by simpa using hup)⟩
  · by_cases hneg:X.hi≤0
    · have hu:(X.hi:ℝ)≤0:=by exact_mod_cast hneg
      simp [Mem,sqQ,hpos,hneg]; exact ⟨by nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr lb) (add_nonpos hu (lb.trans hu))],(by simpa using hup)⟩
    · simpa [Mem,sqQ,hpos,hneg] using And.intro (sq_nonneg x) hup

/-- Dyadic or decimal outward snapping after each arithmetic operation prevents huge intermediate rationals. -/
def snap (D:ℕ) (X:QBox):QBox:=⟨(⌊X.lo*D⌋:ℚ)/D,(⌈X.hi*D⌉:ℚ)/D⟩
theorem mem_snap {X:QBox} {x:ℝ} (h:X.Mem x) {D:ℕ} (hD:0<D):(snap D X).Mem x:=by
  have hp:0<(D:ℚ):=by exact_mod_cast hD
  have hlo:(snap D X).lo≤X.lo:=(div_le_iff₀ hp).2 (Int.floor_le _)
  have hhi:X.hi≤(snap D X).hi:=(le_div_iff₀ hp).2 (Int.le_ceil _)
  exact ⟨(show (((snap D X).lo:ℚ):ℝ)≤(X.lo:ℝ) by exact_mod_cast hlo).trans h.1,
         h.2.trans (show (X.hi:ℝ)≤(((snap D X).hi:ℚ):ℝ) by exact_mod_cast hhi)⟩

def logQ (n:ℕ) (X:QBox) (e1 e2:ℤ):QBox:=⟨scaleLogLo n (X.lo/2^e1) e1,scaleLogHi n (X.hi/2^e2) e2⟩
theorem mem_logQ {X:QBox} {x:ℝ} (h:X.Mem x) (n:ℕ) (e1 e2:ℤ) (hp:0<X.lo)
    (hl:1≤X.lo/2^e1) (hu:1≤X.hi/2^e2):(logQ n X e1 e2).Mem (Real.log x):=by
  have pl:0<(X.lo:ℝ):=by exact_mod_cast hp
  have l:=log_rat_scaled (x:=X.lo) (e:=e1) n hl (by field_simp)
  have u:=log_rat_scaled (x:=X.hi) (e:=e2) n hu (by field_simp)
  exact ⟨l.1.trans (Real.log_le_log pl h.1),(Real.log_le_log (pl.trans_le h.1) h.2).trans u.2⟩

#print axioms mem_times
#print axioms mem_sqQ
#print axioms mem_snap
#print axioms mem_logQ
end QBox
end FranklMaxCert
