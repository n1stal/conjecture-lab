module
public import RandicWindmill
public import Mathlib.Algebra.Order.Floor.Semiring
@[expose] public section
namespace AkbariRandic
noncomputable section
private theorem rpow_nat_bridge (x a:ℝ) (n:ℕ) (hx:0≤x) : (x^a)^n=x^(a*(n:ℝ)) := by
  rw [Real.rpow_mul hx,Real.rpow_natCast]

/-- For every sufficiently large matching size, the generalized windmill has
Randić ratio at most the limiting sharp constant plus an arbitrary epsilon. -/
theorem windmill_asym_upper (ε:ℝ) (hε:0<ε) :
    ∃ K:ℕ,∀ k:ℕ,K≤k → ∃ r:ℕ,r≤k-r ∧
      matchingNumber (windmill (k-r) (2*r+1))=k ∧
      randic (windmill (k-r) (2*r+1)) ≤ (sharpConst+ε)*(k:ℝ)^(2/3:ℝ) := by
  let B := max (1:ℝ) (2/ε)
  obtain ⟨K,hK⟩ := exists_nat_gt (4*B^3)
  refine ⟨K,?_⟩
  intro k hk
  let A:ℝ := k
  have hB1:1≤B := le_max_left _ _
  have hBε:2/ε≤B := le_max_right _ _
  have hkR:(K:ℝ)≤A := by dsimp [A]; exact_mod_cast hk
  have hA:0<A := by nlinarith [pow_le_pow_left₀ (by norm_num:(0:ℝ)≤1) hB1 3]
  let v := (A/4)^(1/3:ℝ)
  have hv0:0≤v := Real.rpow_nonneg (by positivity) _
  have hv3:v^3=A/4 := by
    dsimp [v]
    rw [rpow_nat_bridge _ _ _ (by positivity)]
    norm_num
  have hvB:B≤v := by
    by_contra! hv
    have hp := pow_lt_pow_left₀ hv hv0 (by decide:3≠0)
    linarith
  have hv1:1≤v := hB1.trans hvB
  have hvε:2≤ε*v := by
    have hh := hBε.trans hvB
    simpa [mul_comm] using (div_le_iff₀ hε).1 hh
  let r:=⌊v⌋₊
  have hrlo:(r:ℝ)≤v := Nat.floor_le hv0
  have hrhi:v<(r:ℝ)+1 := Nat.lt_floor_add_one v
  have hvsmall:v≤A/2 := by
    have hh:=mul_nonneg (show 0≤v-1 by linarith) (show 0≤v^2+v by positivity)
    nlinarith only [hh,hv3,hv0]
  have hrr:(r:ℝ)≤A/2 := hrlo.trans hvsmall
  have hrk : r≤k-r := by
    have hh:(r:ℝ)+(r:ℝ)≤(k:ℝ) := by change _≤A; linarith
    exact (by
      have h : r+r≤k := by exact_mod_cast hh
      omega)
  have hrk' : r≤k := by omega
  let s := k-r
  have hsR:(s:ℝ)=A-r := by dsimp [s,A]; rw [Nat.cast_sub hrk']
  have hsPos:0<(s:ℝ) := by nlinarith
  have hsLe:(s:ℝ)≤A := by rw [hsR]; linarith [show 0≤(r:ℝ) by positivity]
  refine ⟨r,hrk,?_⟩
  have hmatch:=windMatching_max (s:=s) (r:=r) hrk
  refine ⟨by rw [hmatch]; dsimp [s]; omega,?_⟩
  let t:=2*r+1
  let D:=Real.sqrt (((t:ℝ)+1)*(2*(s:ℝ)))
  have hD0:0<D := Real.sqrt_pos.2 (by positivity)
  have hD2:D^2=((t:ℝ)+1)*(2*(s:ℝ)) := Real.sq_sqrt (by positivity)
  have hcastT:(t:ℝ)=2*(r:ℝ)+1 := by dsimp [t]; push_cast; ring
  have hD_bound:D≤4*v^2+2*v := by
    apply (sq_le_sq₀ (le_of_lt hD0) (by positivity)).mp
    rw [hD2,hcastT]
    have hR : (r:ℝ)+1≤v+1 := by linarith
    have hM: ((r:ℝ)+1)*(s:ℝ)≤(v+1)*A := mul_le_mul hR hsLe (le_of_lt hsPos) (by positivity)
    have hAs:A=4*v^3 := by linarith
    rw [hAs] at hM
    nlinarith only [hM,sq_nonneg v]
  have hC : (2*(s:ℝ)*t)/D≤D := by
    apply (div_le_iff₀ hD0).2
    have hh:0≤2*(s:ℝ) := by positivity
    nlinarith only [hD2,hh]
  have hP : (s:ℝ)/((t:ℝ)+1)≤2*v^2 := by
    apply (div_le_iff₀ (by positivity : 0<(t:ℝ)+1)).2
    rw [hcastT]
    have hh : 0≤((r:ℝ)+1-v)*v^2 := mul_nonneg (by linarith) (by positivity)
    nlinarith only [hh,hsLe,hv3]
  have hsum : randic (windmill s t)≤6*v^2+2*v := by
    rw [wind_randic_exact]
    change (s:ℝ)/((t:ℝ)+1)+(2*(s:ℝ)*t)/D≤6*v^2+2*v
    linarith only [hC,hP,hD_bound]
  let P:=A^(2/3:ℝ)
  have hP0:0≤P:=Real.rpow_nonneg (le_of_lt hA) _
  have hP3:P^3=A^2 := by
    dsimp [P]
    rw [rpow_nat_bridge _ _ _ (le_of_lt hA)]
    norm_num
  have hsC : sharpConst*P=6*v^2 := by
    have hEq: (sharpConst*P)^3=(6*v^2)^3 := by
      rw [mul_pow,sharpConst_cube,hP3,show A=4*v^3 by linarith]
      ring
    have h0 : 0≤sharpConst*P:=mul_nonneg sharpConst_pos.le hP0
    have h1 : 0≤6*v^2 := by positivity
    rcases lt_trichotomy (sharpConst*P) (6*v^2) with h|h|h
    · have hlt:=pow_lt_pow_left₀ h h0 (by decide:3≠0); linarith
    · exact h
    · have hlt:=pow_lt_pow_left₀ h h1 (by decide:3≠0); linarith
  have hvP:v^2≤P := by
    have h := sharpConst_le_three
    have h' : sharpConst*P≤3*P := mul_le_mul_of_nonneg_right h hP0
    linarith
  have hErr : 2*v≤ε*P := by
    have hh:=mul_le_mul_of_nonneg_right hvε hv0
    have hh' :=mul_le_mul_of_nonneg_left hvP hε.le
    nlinarith only [hh,hh']
  change randic (windmill s t) ≤ (sharpConst+ε)*P
  nlinarith only [hsum,hsC,hErr]

#print axioms windmill_asym_upper
end
end AkbariRandic
