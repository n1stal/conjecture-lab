import EcclesColexDigits

/-! Source only pending guarded replay. All quantities are actual sums of binary
digit counts. These identities provide the integer portion of the hereditary
Ellis--Keller--Lifshitz reconstruction for the union-closed stability proof. -/
namespace UCSizeStability.Hered
open EcclesDimensionFree.Elem

theorem bits_reflect (k a : ℕ) (ha : a<2^k) :
    bits (2^k-1-a)+bits a=k := by
  induction k generalizing a with
  | zero =>
    have : a=0 := by simpa using ha
    simp [this]
  | succ k ih =>
    have hM : 0<2^k := Nat.two_pow_pos k
    have hpow : 2^(k+1)=2^k+2^k := by rw [pow_succ]; omega
    rw [hpow] at ha ⊢
    by_cases h : a<2^k
    · rw [show 2^k+2^k-1-a=2^k+(2^k-1-a) by omega,
        bits_top k _ (by omega)]
      have hh := ih a h
      omega
    · let v := a-2^k
      have hv : v<2^k := by dsimp [v]; omega
      have hav : a=2^k+v := by dsimp [v]; omega
      rw [hav,show 2^k+2^k-1-(2^k+v)=2^k-1-v by omega,bits_top k v hv]
      have hh := ih v hv
      omega

theorem W_reflect (k h : ℕ) (hh : h≤2^k) :
    W (2^k-h)+k*h=W (2^k)+W h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have h₀ := ih (by omega)
    have hb := bits_reflect k h (by omega)
    have hw := W_succ (2^k-1-h)
    rw [show 2^k-1-h+1=2^k-h by omega] at hw
    rw [show 2^k-(h+1)=2^k-1-h by omega,W_succ h,Nat.mul_succ]
    omega

theorem W_interval_upper (k c r : ℕ) (h : c+r≤2^k) :
    W (c+r)+W r≤W c+k*r := by
  have hc := W_reflect k c (by omega)
  have hl := W_reflect k (c+r) h
  have hp := colex_super (2^k-(c+r)) r
  rw [show 2^k-(c+r)+r=2^k-c by omega] at hp
  rw [Nat.mul_add] at hl
  omega

/-- If the removed section fits twice in the binary remainder, the split
pays one unit of deficit per removed row beyond the edge between sections. -/
theorem one_bootstrap (k c h : ℕ) (hc : c≤2^k) (hh : 2*h≤c) :
    W (2^k+c-h)+W h+2*h≤W (2^k+c) := by
  rw [show 2^k+c-h=2^k+(c-h) by omega,W_top k (c-h) (by omega),W_top k c hc]
  have hs := colex_super (c-h) h
  rw [show c-h+h=c by omega, min_eq_right (by omega : h≤c-h)] at hs
  omega

/-- Near a binary boundary a sufficiently small two-coordinate leakage
still pays the portion in excess of the remainder. -/
theorem two_scalar (k c h : ℕ) (hc : c≤2^k) (hh : 4*h≤2^k) :
    W (2^k+c-h)+W h+h+(h-c)≤W (2^k+c) := by
  by_cases hhc : h≤c
  · rw [show 2^k+c-h=2^k+(c-h) by omega,W_top k (c-h) (by omega),W_top k c hc]
    have hs := colex_super (c-h) h
    rw [show c-h+h=c by omega] at hs
    omega
  · cases k with
    | zero => simp only [pow_zero] at hh; omega
    | succ k =>
      cases k with
      | zero => change 4*h≤2 at hh; omega
      | succ j =>
        let r := h-c
        have hcr : c+r=h := by dsimp [r]; omega
        have hpow : 2^(j+2)=4*2^j := by
          rw [pow_add]; simp [Nat.mul_comm]
        have hcut : c+r≤2^j := by
          change 4*h≤2^(j+2) at hh
          rw [hpow] at hh
          omega
        have hr := W_reflect (j+2) r (by omega)
        have hI := W_interval_upper j c r hcut
        rw [hcr] at hI
        rw [Nat.add_mul] at hr
        change W (2^(j+2)+c-h)+W h+h+(h-c)≤W (2^(j+2)+c)
        rw [show 2^(j+2)+c-h=2^(j+2)-r by dsimp [r]; omega,W_top (j+2) c hc]
        omega

/-- Nonzero outward degree and above-quarter absent section cost their
smaller excess. In particular an optimum inside a half-cube has an unused
coordinate (by induction on the ground). -/
theorem above_power_split (k a b : ℕ) (ha : 2^k≤a) (hab : a+b≤2*2^k) :
    W a+W b+b+min (a-2^k) b≤W (a+b) := by
  let d := a-2^k
  have hd : d≤2^k := by dsimp [d]; omega
  have hdb : d+b≤2^k := by dsimp [d]; omega
  have h1 := W_top k d hd
  have h2 := W_top k (d+b) hdb
  have hs := colex_super d b
  have H : 2^k+d=a := by dsimp [d]; omega
  rw [H] at h1
  rw [←Nat.add_assoc,H] at h2
  change W a+W b+b+min d b≤W (a+b)
  omega

/-- This convenient uniform bound on the ordinary edge boundary of colex
is all the least-influence argument needs. -/
theorem colex_boundary (n m : ℕ) (hm : m≤2^n) :
    n*m≤2*W m+2^n := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    have hpow : 2^(n+1)=2^n+2^n := by rw [pow_succ]; omega
    have hsmall (j : ℕ) (hj : j≤2^n) : (n+1)*j≤2*W j+2^(n+1) := by
      have hh := ih j hj
      rw [Nat.succ_mul,hpow]
      omega
    by_cases hx : m≤2^n
    · exact hsmall m hx
    · let r := 2^(n+1)-m
      have hmr : m+r=2^(n+1) := by dsimp [r]; omega
      have hr₀ : r≤2^n := by omega
      have hs := hsmall r hr₀
      have hw := W_reflect (n+1) r (by omega)
      rw [show 2^(n+1)-r=m by omega] at hw
      have hp := W_pow (n+1)
      have htimes : (n+1)*m+(n+1)*r=(n+1)*2^(n+1) := by
        rw [←Nat.mul_add,hmr]
      omega

#print axioms W_reflect
#print axioms two_scalar
#print axioms colex_boundary
end UCSizeStability.Hered
