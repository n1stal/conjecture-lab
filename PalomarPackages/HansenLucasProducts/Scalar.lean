module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Nat.Cast.Order.Basic

@[expose] public section
namespace HL
open scoped BigOperators

set_option maxHeartbeats 1000000

def ps (m : ℕ) (f : ℝ → ℝ) : ℝ := ∑ i ∈ Finset.range m, f ((i:ℝ)+1)

lemma ps_add (m : ℕ) (f g : ℝ → ℝ) : ps m (fun x=>f x+g x)=ps m f+ps m g := by
  simp [ps, Finset.sum_add_distrib]
lemma ps_mul (m : ℕ) (c : ℝ) (f : ℝ → ℝ) : ps m (fun x=>c*f x)=c*ps m f := by
  simp [ps, Finset.mul_sum]

lemma sumPow1 (N : ℕ) : ps N (fun x=>x^1) = ((((1:ℝ)/2) * (N:ℝ)) + (((1:ℝ)/2) * ((N:ℝ))^2)) := by
  induction N with
  | zero => norm_num [ps]
  | succ N ih =>
      simp only [ps, Finset.sum_range_succ] at ih ⊢
      rw [ih, Nat.cast_succ]
      ring

lemma sumPow2 (N : ℕ) : ps N (fun x=>x^2) = ((((1:ℝ)/2) * ((N:ℝ))^2) + (((1:ℝ)/3) * ((N:ℝ))^3) + (((1:ℝ)/6) * (N:ℝ))) := by
  induction N with
  | zero => norm_num [ps]
  | succ N ih =>
      simp only [ps, Finset.sum_range_succ] at ih ⊢
      rw [ih, Nat.cast_succ]
      ring

lemma sumPow3 (N : ℕ) : ps N (fun x=>x^3) = ((((1:ℝ)/2) * ((N:ℝ))^3) + (((1:ℝ)/4) * ((N:ℝ))^2) + (((1:ℝ)/4) * ((N:ℝ))^4)) := by
  induction N with
  | zero => norm_num [ps]
  | succ N ih =>
      simp only [ps, Finset.sum_range_succ] at ih ⊢
      rw [ih, Nat.cast_succ]
      ring

lemma sumPow4 (N : ℕ) : ps N (fun x=>x^4) = ((((1:ℝ)/2) * ((N:ℝ))^4) + (((-1:ℝ)/30) * (N:ℝ)) + (((1:ℝ)/3) * ((N:ℝ))^3) + (((1:ℝ)/5) * ((N:ℝ))^5)) := by
  induction N with
  | zero => norm_num [ps]
  | succ N ih =>
      simp only [ps, Finset.sum_range_succ] at ih ⊢
      rw [ih, Nat.cast_succ]
      ring

lemma sumPow5 (N : ℕ) : ps N (fun x=>x^5) = ((((1:ℝ)/2) * ((N:ℝ))^5) + (((-1:ℝ)/12) * ((N:ℝ))^2) + (((1:ℝ)/6) * ((N:ℝ))^6) + (((5:ℝ)/12) * ((N:ℝ))^4)) := by
  induction N with
  | zero => norm_num [ps]
  | succ N ih =>
      simp only [ps, Finset.sum_range_succ] at ih ⊢
      rw [ih, Nat.cast_succ]
      ring

lemma sumPow6 (N : ℕ) : ps N (fun x=>x^6) = ((((1:ℝ)/2) * ((N:ℝ))^5) + (((1:ℝ)/2) * ((N:ℝ))^6) + (((-1:ℝ)/6) * ((N:ℝ))^3) + (((1:ℝ)/7) * ((N:ℝ))^7) + (((1:ℝ)/42) * (N:ℝ))) := by
  induction N with
  | zero => norm_num [ps]
  | succ N ih =>
      simp only [ps, Finset.sum_range_succ] at ih ⊢
      rw [ih, Nat.cast_succ]
      ring

lemma sumPow7 (N : ℕ) : ps N (fun x=>x^7) = ((((1:ℝ)/2) * ((N:ℝ))^7) + (((-7:ℝ)/24) * ((N:ℝ))^4) + (((1:ℝ)/8) * ((N:ℝ))^8) + (((1:ℝ)/12) * ((N:ℝ))^2) + (((7:ℝ)/12) * ((N:ℝ))^6)) := by
  induction N with
  | zero => norm_num [ps]
  | succ N ih =>
      simp only [ps, Finset.sum_range_succ] at ih ⊢
      rw [ih, Nat.cast_succ]
      ring

lemma f_scaled (N : ℕ) :
    ps (4*N) (fun x=>((x)^4 + (((1:ℝ)/3) * (x)^3) + (((2:ℝ)/3) * (x)^5) + (((6*(N:ℝ)))^2 * (x)^2) + ((-2:ℝ) * (6*(N:ℝ)) * (x)^3) + (((-4:ℝ)/3) * (6*(N:ℝ)) * (x)^4) + (((-2:ℝ)/3) * (6*(N:ℝ)) * (x)^2) + (((1:ℝ)/3) * x * ((6*(N:ℝ)))^2) + (((2:ℝ)/3) * ((6*(N:ℝ)))^2 * (x)^3))) =
      ((((-52:ℝ)/45) * ((N:ℝ))^2) + (((-2:ℝ)/15) * (N:ℝ)) + (((544:ℝ)/9) * ((N:ℝ))^4) + (((4352:ℝ)/15) * ((N:ℝ))^5) + (((15872:ℝ)/45) * ((N:ℝ))^6)) := by
  let n : ℝ := 6*(N:ℝ)
  change ps (4*N) (fun x=>((x)^4 + (((1:ℝ)/3) * (x)^3) + (((2:ℝ)/3) * (x)^5) + ((n)^2 * (x)^2) + ((-2:ℝ) * n * (x)^3) + (((-4:ℝ)/3) * n * (x)^4) + (((-2:ℝ)/3) * n * (x)^2) + (((1:ℝ)/3) * x * (n)^2) + (((2:ℝ)/3) * (n)^2 * (x)^3))) = _
  calc
    _ = ps (4*N) (fun x=>(((2:ℝ)/3)) * x^5 + (((1:ℝ) + (((-4:ℝ)/3) * n))) * x^4 + ((((1:ℝ)/3) + ((-2:ℝ) * n) + (((2:ℝ)/3) * (n)^2))) * x^3 + (((n)^2 + (((-2:ℝ)/3) * n))) * x^2 + ((((1:ℝ)/3) * (n)^2)) * x^1) := by
      unfold ps
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      simp only [ps_add, ps_mul, sumPow5, sumPow4, sumPow3, sumPow2, sumPow1, Nat.cast_mul, Nat.cast_ofNat]
      dsimp [n]
      ring

lemma v_scaled (N : ℕ) :
    ps (3*N) (fun x=>((((-1:ℝ)/2) * (x)^5) + (((-1:ℝ)/2) * (x)^7) + (((-11:ℝ)/6) * ((6*(N:ℝ)))^2 * (x)^5) + (((-7:ℝ)/6) * ((6*(N:ℝ)))^2 * (x)^3) + (((1:ℝ)/3) * ((6*(N:ℝ)))^3 * (x)^2) + (((2:ℝ)/3) * ((6*(N:ℝ)))^3 * (x)^4) + (((4:ℝ)/3) * (6*(N:ℝ)) * (x)^4) + (((5:ℝ)/3) * (6*(N:ℝ)) * (x)^6))) =
      ((((-117:ℝ)/80) * ((N:ℝ))^4) + (((-3:ℝ)/35) * ((N:ℝ))^2) + (((81:ℝ)/4) * ((N:ℝ))^5) + (((3645:ℝ)/4) * ((N:ℝ))^7) + (((7857:ℝ)/40) * ((N:ℝ))^6) + (((948429:ℝ)/560) * ((N:ℝ))^8)) := by
  let n : ℝ := 6*(N:ℝ)
  change ps (3*N) (fun x=>((((-1:ℝ)/2) * (x)^5) + (((-1:ℝ)/2) * (x)^7) + (((-11:ℝ)/6) * (n)^2 * (x)^5) + (((-7:ℝ)/6) * (n)^2 * (x)^3) + (((1:ℝ)/3) * (n)^3 * (x)^2) + (((2:ℝ)/3) * (n)^3 * (x)^4) + (((4:ℝ)/3) * n * (x)^4) + (((5:ℝ)/3) * n * (x)^6))) = _
  calc
    _ = ps (3*N) (fun x=>(((-1:ℝ)/2)) * x^7 + ((((5:ℝ)/3) * n)) * x^6 + ((((-1:ℝ)/2) + (((-11:ℝ)/6) * (n)^2))) * x^5 + (((((2:ℝ)/3) * (n)^3) + (((4:ℝ)/3) * n))) * x^4 + ((((-7:ℝ)/6) * (n)^2)) * x^3 + ((((1:ℝ)/3) * (n)^3)) * x^2) := by
      unfold ps
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      simp only [ps_add, ps_mul, sumPow7, sumPow6, sumPow5, sumPow4, sumPow3, sumPow2, Nat.cast_mul, Nat.cast_ofNat]
      dsimp [n]
      ring

lemma d_scaled (N : ℕ) :
    ps (3*N) (fun x=>((x)^4 + (((6*(N:ℝ)))^2 * (x)^2) + ((-2:ℝ) * (6*(N:ℝ)) * (x)^3))) =
      ((((-1:ℝ)/10) * (N:ℝ)) + (((81:ℝ)/2) * ((N:ℝ))^4) + (((648:ℝ)/5) * ((N:ℝ))^5)) := by
  let n : ℝ := 6*(N:ℝ)
  change ps (3*N) (fun x=>((x)^4 + ((n)^2 * (x)^2) + ((-2:ℝ) * n * (x)^3))) = _
  calc
    _ = ps (3*N) (fun x=>((1:ℝ)) * x^4 + (((-2:ℝ) * n)) * x^3 + ((n)^2) * x^2) := by
      unfold ps
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      simp only [ps_add, ps_mul, sumPow4, sumPow3, sumPow2, Nat.cast_mul, Nat.cast_ofNat]
      dsimp [n]
      ring


noncomputable def tailF (N : ℕ) : ℝ :=
  ps (4*N) (fun x=>2*(6*(N:ℝ)-x)^2*x*(x+1)*(2*x+1)/6)

noncomputable def tailD (N : ℕ) : ℝ :=
  ps (3*N) (fun x=>(x*(6*(N:ℝ)-x))^2)

noncomputable def tailV (N : ℕ) : ℝ :=
  ps (3*N) (fun x=>2*(6*(N:ℝ)-x)*(x*(6*(N:ℝ)-x))*
    ((6*(N:ℝ))*x*(x+1)*(2*x+1)/6-(x*(x+1)/2)^2)
    -x*(6*(N:ℝ)-x)*(x*(6*(N:ℝ)-x))^2)


lemma tailF_eq (N : ℕ) : tailF N = ((((-52:ℝ)/45) * ((N:ℝ))^2) + (((-2:ℝ)/15) * (N:ℝ)) + (((544:ℝ)/9) * ((N:ℝ))^4) + (((4352:ℝ)/15) * ((N:ℝ))^5) + (((15872:ℝ)/45) * ((N:ℝ))^6)) := by
  unfold tailF
  convert f_scaled N using 1
  unfold ps
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma tailD_eq (N : ℕ) : tailD N = ((((-1:ℝ)/10) * (N:ℝ)) + (((81:ℝ)/2) * ((N:ℝ))^4) + (((648:ℝ)/5) * ((N:ℝ))^5)) := by
  unfold tailD
  convert d_scaled N using 1
  unfold ps
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma tailV_eq (N : ℕ) : tailV N = ((((-117:ℝ)/80) * ((N:ℝ))^4) + (((-3:ℝ)/35) * ((N:ℝ))^2) + (((81:ℝ)/4) * ((N:ℝ))^5) + (((3645:ℝ)/4) * ((N:ℝ))^7) + (((7857:ℝ)/40) * ((N:ℝ))^6) + (((948429:ℝ)/560) * ((N:ℝ))^8)) := by
  unfold tailV
  convert v_scaled N using 1
  unfold ps
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma tailF_bound (N : ℕ) (hN : 100≤N) : tailF N+(6*(N:ℝ))^4 ≤ ((88/1000:ℝ)*(6*(N:ℝ))^3)^2 := by
  rw [tailF_eq]
  let u : ℝ := (N:ℝ)-100
  have hu : 0≤u := by dsimp [u]; exact sub_nonneg.mpr (by exact_mod_cast hN)
  have hNu : (N:ℝ)=u+100 := by dsimp [u]; ring
  apply sub_nonneg.mp
  rw [hNu]
  calc
    _ = ((5555975122680:ℝ) + (((1208384:ℝ)/140625) * (u)^6) + (((3041024:ℝ)/625) * (u)^5) + (((51413392:ℝ)/45) * (u)^4) + (((426909440:ℝ)/3) * (u)^3) + (((445801920052:ℝ)/45) * (u)^2) + (((5476270936802:ℝ)/15) * u)) := by ring
    _ ≥ 0 := by positivity

lemma tailV_bound (N : ℕ) (hN : 1≤N) : (3/50:ℝ)*(6*(N:ℝ))^3*tailD N ≤ tailV N := by
  rw [tailV_eq,tailD_eq]
  let u : ℝ := (N:ℝ)-1
  have hu : 0≤u := by dsimp [u]; exact sub_nonneg.mpr (by exact_mod_cast hN)
  have hNu : (N:ℝ)=u+1 := by dsimp [u]; ring
  apply sub_nonneg.mp
  rw [hNu]
  calc
    _ = (((3084:ℝ)/5) + (((196101:ℝ)/14000) * (u)^8) + (((1744497:ℝ)/3500) * (u)^7) + (((2304711:ℝ)/125) * (u)^3) + (((3293217:ℝ)/1000) * (u)^6) + (((3583659:ℝ)/875) * u) + (((5048487:ℝ)/500) * (u)^5) + (((10197042:ℝ)/875) * (u)^2) + (((35101827:ℝ)/2000) * (u)^4)) := by ring
    _ ≥ 0 := by positivity

end HL
