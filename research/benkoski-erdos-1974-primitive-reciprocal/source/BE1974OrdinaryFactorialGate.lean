module
public import BE1974OrdinaryFactorialBlocks

@[expose] public section
namespace BenkoskiErdos1974
open Finset
open scoped BigOperators Classical

set_option exponentiation.threshold 1000
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
/-- The exact integer arithmetic certificate. No floating arithmetic,
external computation, or native decision procedure. -/
theorem factorial_constant_gate :
    3*(622:ℕ).factorial*(383:ℕ).factorial*695^117 ≤
      622^622*69^383*(116:ℕ).factorial := by
  decide

/-- The full finite product comparison at arbitrarily large integer scale. -/
theorem factorial_high_gate (t:ℕ) :
    ((622*t).factorial:ℝ)*((383*t).factorial:ℝ)*
      ((695:ℝ)*(t:ℝ))^(117*t) ≤
    ((622:ℝ)*(t:ℝ))^(622*t)*((69:ℝ)*(t:ℝ))^(383*t)*
      ((117*t).factorial:ℝ) := by
  have h1 : ((622*t).factorial:ℝ)≤(((622:ℕ).factorial:ℝ)*(t:ℝ)^622)^t := by
    exact_mod_cast factorial_upper_blocks 622 t
  have h2 : ((383*t).factorial:ℝ)≤(((383:ℕ).factorial:ℝ)*(t:ℝ)^383)^t := by
    exact_mod_cast factorial_upper_blocks 383 t
  have h3 := factorial_117_lower t
  let A : ℝ := ((622:ℕ).factorial:ℝ)
  let B : ℝ := ((383:ℕ).factorial:ℝ)
  let C : ℝ := ((116:ℕ).factorial:ℝ)
  let U : ℝ := (695:ℝ)^117
  let L : ℝ := (622:ℝ)^622
  let R : ℝ := (69:ℝ)^383
  let x : ℝ := t
  have hA:0≤A := by dsimp [A]; positivity
  have hB:0≤B := by dsimp [B]; positivity
  have hC:0≤C := by dsimp [C]; positivity
  have hU:0≤U := by dsimp [U]; positivity
  have hL:0≤L := by dsimp [L]; positivity
  have hR:0≤R := by dsimp [R]; positivity
  have hx:0≤x := by dsimp [x]; positivity
  have hcon : 3*A*B*U≤L*R*C := by
    dsimp [A,B,U,L,R,C]
    exact_mod_cast factorial_constant_gate
  have hcon' : A*B*U≤L*R*C/3 := by linarith
  have p695 : ((695:ℝ)*(t:ℝ))^(117*t)=(U*x^117)^t := by
    dsimp [U,x]
    rw [pow_mul,mul_pow]
  have p622 : ((622:ℝ)*(t:ℝ))^(622*t)=(L*x^622)^t := by
    dsimp [L,x]
    rw [pow_mul,mul_pow]
  have p69 : ((69:ℝ)*(t:ℝ))^(383*t)=(R*x^383)^t := by
    dsimp [R,x]
    rw [pow_mul,mul_pow]
  rw [p695,p622,p69]
  change ((622*t).factorial:ℝ)*((383*t).factorial:ℝ)*(U*x^117)^t≤_
  calc
    _ ≤ (A*x^622)^t*(B*x^383)^t*(U*x^117)^t :=
      mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity)
    _ = ((A*B*U)*x^1122)^t := by
      rw [←mul_pow,←mul_pow]
      congr 1
      ring
    _ ≤ ((L*R*C/3)*x^1122)^t :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hcon' (by positivity)) _
    _ = (L*x^622)^t*(R*x^383)^t*(C*x^117/3)^t := by
      rw [←mul_pow,←mul_pow]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

end BenkoskiErdos1974
