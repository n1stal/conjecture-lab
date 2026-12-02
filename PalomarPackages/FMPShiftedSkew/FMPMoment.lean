module
public import FMPBinomial

@[expose] public section
open Polynomial Finset
namespace FMPAlgebra

theorem linSum_add (A B:ℚ[X]):linSum (A+B)=linSum A+linSum B := by
  simp [linSum,sumPoly_add]
theorem linSum_sub (A B:ℚ[X]):linSum (A-B)=linSum A-linSum B := by
  simp [linSum,sumPoly_sub]
theorem linSum_C_mul (c:ℚ)(A:ℚ[X]):linSum (C c*A)=c*linSum A := by
  simp [linSum,sumPoly_C_mul]
theorem linSum_zero:linSum 0=0 := by
  unfold linSum
  rw [sumPoly_unique (Q:=0) (by intro t; simp)]
  simp
theorem linSum_sum {ι:Type*} (s:Finset ι)(f:ι→ℚ[X]):
    linSum (∑i∈s,f i)=∑i∈s,linSum (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [linSum_zero]
  | insert a s ha ih => simp [ha,linSum_add,ih]

noncomputable def f0 (b r:ℕ):ℚ[X] := chooseP (b:ℤ) (b+r)
noncomputable def normM (b r:ℕ)(P:ℚ[X]):ℚ := linSum (f0 b r * P)/linSum (f0 b r)

theorem f0_lin_ne (b r:ℕ):linSum (f0 b r)≠0 := by
  unfold f0
  rw [linSum_choose_root]
  have h1:(b.factorial:ℚ)≠0 := by exact_mod_cast Nat.factorial_ne_zero b
  have h2:(r.factorial:ℚ)≠0 := by exact_mod_cast Nat.factorial_ne_zero r
  have h3:((b+r+1).factorial:ℚ)≠0 := by exact_mod_cast Nat.factorial_ne_zero (b+r+1)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) h1) h2) h3

theorem normM_C_mul (b r:ℕ)(c:ℚ)(P:ℚ[X]):normM b r (C c*P)=c*normM b r P := by
  unfold normM
  rw [show f0 b r * (C c*P)=C c*(f0 b r*P) by ring,linSum_C_mul]
  ring

theorem normM_add (b r:ℕ)(P Q:ℚ[X]):normM b r (P+Q)=normM b r P+normM b r Q := by
  simp [normM,mul_add,linSum_add,add_div]
theorem normM_sub (b r:ℕ)(P Q:ℚ[X]):normM b r (P-Q)=normM b r P-normM b r Q := by
  simp [normM,mul_sub,linSum_sub,sub_div]
theorem normM_zero (b r:ℕ):normM b r 0=0 := by simp [normM,linSum_zero]
theorem normM_sum {ι:Type*} (b r:ℕ)(s:Finset ι)(f:ι→ℚ[X]):
    normM b r (∑i∈s,f i)=∑i∈s,normM b r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [normM_zero]
  | insert a s ha ih => simp [ha,normM_add,ih]

theorem f0_mul_choose (b r j:ℕ):
    f0 b r*chooseP (-(r:ℤ)) j =
      C (((b+r+j).choose (b+r)):ℚ)*chooseP (b:ℤ) (b+r+j) := by
  have h := Ring.choose_smul_choose (X + C (b:ℚ)) (show b+r≤b+r+j by omega)
  rw [nsmul_eq_mul,← C_eq_natCast,Nat.add_sub_cancel_left] at h
  unfold f0 chooseP
  rw [show X + C (b:ℚ) - (↑(b+r):ℚ[X]) = X + C (((-(r:ℤ)):ℤ):ℚ) by push_cast; simp; ring] at h
  simpa using h.symm

theorem normM_choose (b r j:ℕ):
    normM b r (chooseP (-(r:ℤ)) j)=
      (-1:ℚ)^j * (b+r+1:ℚ)/(b+r+1+j) * ((r+j).choose j:ℚ) := by
  unfold normM
  rw [f0_mul_choose,linSum_C_mul, f0,linSum_choose_root,
    show b+r+j=b+(r+j) by omega,linSum_choose_root,pow_add]
  have h1 := Nat.choose_mul_factorial_mul_factorial (n:=b+r+j) (k:=b+r) (by omega)
  rw [show b+r+j-(b+r)=j by omega] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial (n:=r+j) (k:=j) (by omega)
  rw [show r+j-j=r by omega] at h2
  have h1' : ((b+r+j).choose (b+r):ℚ)*((b+r).factorial:ℚ)*(j.factorial:ℚ)=((b+r+j).factorial:ℚ) := by exact_mod_cast h1
  have h2' : ((r+j).choose j:ℚ)*(j.factorial:ℚ)*(r.factorial:ℚ)=((r+j).factorial:ℚ) := by
    exact_mod_cast h2
  rw [Nat.factorial_succ (b+r),Nat.factorial_succ (b+(r+j))]
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hf1:(b.factorial:ℚ)≠0 := by exact_mod_cast Nat.factorial_ne_zero b
  have hf2:(r.factorial:ℚ)≠0 := by exact_mod_cast Nat.factorial_ne_zero r
  have hf3:(j.factorial:ℚ)≠0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hf4:((b+r).factorial:ℚ)≠0 := by exact_mod_cast Nat.factorial_ne_zero (b+r)
  have hf5:((b+r+j).factorial:ℚ)≠0 := by exact_mod_cast Nat.factorial_ne_zero (b+r+j)
  have hf6:(-1:ℚ)^r≠0 := by positivity
  have ha:(b+r+1:ℚ)≠0 := by positivity
  have haj:(b+r+1+j:ℚ)≠0 := by positivity
  simp only [← Nat.add_assoc]
  have hc : (((b+r+j).choose (b+r)):ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  rw [← h1',← h2']
  field_simp
  ring

#print axioms normM_choose
end FMPAlgebra
