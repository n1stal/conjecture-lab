module
public import ClarkePolynomials
@[expose] public section
namespace ClarkeDilates
open scoped BigOperators
noncomputable section

def truncated (f:ℕ→ℚ)(r j:ℕ):ℚ := if j≤r then f (r-j) else 0

def dimensionFilter (f:ℕ→ℚ)(r:ℕ):ℚ :=
  truncated f r 0-7*truncated f r 1+21*truncated f r 2-35*truncated f r 3+
    35*truncated f r 4-21*truncated f r 5+7*truncated f r 6-truncated f r 7

def traceFilter (f:ℕ→ℚ)(r:ℕ):ℚ :=
  truncated f r 0-truncated f r 1-3*truncated f r 2+3*truncated f r 3+
    3*truncated f r 4-3*truncated f r 5-truncated f r 6+truncated f r 7

/-- Coefficients of actual equivariant h* numerator of the m-th dilate,
evaluated at the identity and at the coordinate-swap involution respectively. -/
def dimCoeff (m r:ℕ):ℚ := dimensionFilter (fun k=>(fullCount (m*k):ℚ)) r
def traceCoeff (m r:ℕ):ℚ := traceFilter (fun k=>(actualFixedCount (m*k):ℚ)) r

def effective (m:ℕ):Prop := ∀r:ℕ, -dimCoeff m r≤traceCoeff m r ∧ traceCoeff m r≤dimCoeff m r

theorem dimCoeff_formula (m r:ℕ):
    dimCoeff m r=dimensionFilter (fun k=>fullPoly ((m:ℚ)*k)) r := by
  unfold dimCoeff
  congr 1
  funext k
  rw [fullCount_poly,Nat.cast_mul]

theorem fixedEven_mul (a k:ℕ):
    (fixedCount ((2*a+2)*k):ℚ)=evenPoly (((a:ℚ)+1)*k) := by
  rw [show (2*a+2)*k=2*((a+1)*k) by ring,fixed_even_poly]
  push_cast
  rfl

theorem fixedOdd_mul (a k:ℕ):
    (fixedCount ((2*a+3)*k):ℚ)=
      if k%2=0 then evenPoly ((2*(a:ℚ)+3)*k/2)
      else oddPoly (((2*(a:ℚ)+3)*k-1)/2) := by
  have H:=Nat.mod_add_div k 2
  by_cases h:k%2=0
  · have hk:k=2*(k/2):=by omega
    rw [ite_eq_left h,show (2*a+3)*k=2*((2*a+3)*(k/2)) by nth_rw 1 [hk]; ring,
      fixed_even_poly]
    have hr:(k:ℚ)=2*(k/2:ℕ) := by exact_mod_cast hk
    push_cast
    rw [hr]
    congr 1
    ring
  · have hk:k=2*(k/2)+1:=by omega
    have hm:(2*a+3)*k=2*((2*a+3)*(k/2)+(a+1))+1 := by nth_rw 1 [hk]; ring
    rw [ite_eq_right h,hm,fixed_odd_poly]
    have hr:(k:ℚ)=2*(k/2:ℕ)+1 := by exact_mod_cast hk
    push_cast
    rw [hr]
    congr 1
    ring

theorem traceCoeff_even_formula (a r:ℕ):
    traceCoeff (2*a+2) r=traceFilter (fun k=>evenPoly (((a:ℚ)+1)*k)) r := by
  unfold traceCoeff
  congr 1
  funext k
  rw [actualFixedCount_eq,fixedEven_mul]

theorem traceCoeff_odd_formula (a r:ℕ):
    traceCoeff (2*a+3) r=traceFilter (fun k=>if k%2=0 then evenPoly ((2*(a:ℚ)+3)*k/2)
      else oddPoly (((2*(a:ℚ)+3)*k-1)/2)) r := by
  unfold traceCoeff
  congr 1
  funext k
  rw [actualFixedCount_eq,fixedOdd_mul]

theorem dimCoeff_tail (m r:ℕ)(h:7≤r):dimCoeff m r=0 := by
  rw [dimCoeff_formula]
  unfold dimensionFilter truncated
  simp only [show 0≤r by omega,show 1≤r by omega,show 2≤r by omega,show 3≤r by omega,
    show 4≤r by omega,show 5≤r by omega,show 6≤r by omega,h,ite_true]
  simp only [Nat.cast_sub (show 0≤r by omega),Nat.cast_sub (show 1≤r by omega),
    Nat.cast_sub (show 2≤r by omega),Nat.cast_sub (show 3≤r by omega),
    Nat.cast_sub (show 4≤r by omega),Nat.cast_sub (show 5≤r by omega),
    Nat.cast_sub (show 6≤r by omega),Nat.cast_sub h]
  simp [fullPoly,bin6]
  ring

theorem traceCoeff_even_tail (a r:ℕ)(h:7≤r):traceCoeff (2*a+2) r=0 := by
  rw [traceCoeff_even_formula]
  unfold traceFilter truncated
  simp only [show 0≤r by omega,show 1≤r by omega,show 2≤r by omega,show 3≤r by omega,
    show 4≤r by omega,show 5≤r by omega,show 6≤r by omega,h,ite_true]
  simp only [Nat.cast_sub (show 0≤r by omega),Nat.cast_sub (show 1≤r by omega),
    Nat.cast_sub (show 2≤r by omega),Nat.cast_sub (show 3≤r by omega),
    Nat.cast_sub (show 4≤r by omega),Nat.cast_sub (show 5≤r by omega),
    Nat.cast_sub (show 6≤r by omega),Nat.cast_sub h]
  simp [evenPoly,bin3]
  ring

theorem traceCoeff_odd_tail (a r:ℕ)(h:7≤r):traceCoeff (2*a+3) r=0 := by
  rw [traceCoeff_odd_formula]
  unfold traceFilter truncated
  simp only [show 0≤r by omega,show 1≤r by omega,show 2≤r by omega,show 3≤r by omega,
    show 4≤r by omega,show 5≤r by omega,show 6≤r by omega,h,ite_true]
  by_cases hp:r%2=0
  · simp only [show (r-0)%2=0 by omega,show (r-1)%2≠0 by omega,show (r-2)%2=0 by omega,
      show (r-3)%2≠0 by omega,show (r-4)%2=0 by omega,show (r-5)%2≠0 by omega,
      show (r-6)%2=0 by omega,show (r-7)%2≠0 by omega,ite_true,ite_false]
    simp only [Nat.cast_sub (show 0≤r by omega),Nat.cast_sub (show 1≤r by omega),
      Nat.cast_sub (show 2≤r by omega),Nat.cast_sub (show 3≤r by omega),
      Nat.cast_sub (show 4≤r by omega),Nat.cast_sub (show 5≤r by omega),
      Nat.cast_sub (show 6≤r by omega),Nat.cast_sub h]
    simp [evenPoly,oddPoly,bin3]
    ring
  · simp only [show (r-0)%2≠0 by omega,show (r-1)%2=0 by omega,show (r-2)%2≠0 by omega,
      show (r-3)%2=0 by omega,show (r-4)%2≠0 by omega,show (r-5)%2=0 by omega,
      show (r-6)%2≠0 by omega,show (r-7)%2=0 by omega,ite_true,ite_false]
    simp only [Nat.cast_sub (show 0≤r by omega),Nat.cast_sub (show 1≤r by omega),
      Nat.cast_sub (show 2≤r by omega),Nat.cast_sub (show 3≤r by omega),
      Nat.cast_sub (show 4≤r by omega),Nat.cast_sub (show 5≤r by omega),
      Nat.cast_sub (show 6≤r by omega),Nat.cast_sub h]
    simp [evenPoly,oddPoly,bin3]
    ring

end
end ClarkeDilates
