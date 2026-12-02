module
public import RobustLower
@[expose] public section

open scoped BigOperators
namespace RobustSumset

def hitCount {q d:ℕ} (h:Fin d→Fin q→Bool)(w:Word q d):ℕ :=
  ∑ i, if h i (w i) then 1 else 0

def ternaryOnes {d:ℕ}(w:Word 3 d):ℕ :=
  hitCount (fun _ a=>decide (a=1)) w

def binaryDiff {d:ℕ}(y x:Word 2 d):ℕ :=
  hitCount (fun i a=>decide (a≠y i)) x

theorem bitSum_ones {d:ℕ}(x y:Word 2 d):
    ternaryOnes (bitSum x y)=binaryDiff y x := by
  unfold ternaryOnes binaryDiff hitCount
  apply Finset.sum_congr rfl
  intro i _
  change (if decide (sumBit (x i) (y i)=1) then 1 else 0 : ℕ) =
      (if decide (x i≠y i) then 1 else 0)
  generalize x i = a
  generalize y i = b
  fin_cases a <;> fin_cases b <;> decide

theorem sum_hit_moment (q d:ℕ)(h:Fin d→Fin q→Bool)(z s:ℝ)
    (hs:∀ i, (∑ a:Fin q,z^(if h i a then 1 else 0 : ℕ))=s):
    (∑ w:Word q d,z^hitCount h w)=s^d := by
  unfold hitCount
  simp_rw [←Finset.prod_pow_eq_pow_sum]
  calc
    _ = ∏ i : Fin d, ∑ a : Fin q, z^(if h i a then 1 else 0 : ℕ) :=
      (Fintype.prod_sum (fun i (a:Fin q)=>z^(if h i a then 1 else 0 : ℕ))).symm
    _ = _ := by simp only [hs, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem ternary_moment (d:ℕ)(z:ℝ):
    (∑ w:Word 3 d,z^ternaryOnes w)=(2+z)^d := by
  apply sum_hit_moment
  intro i
  simp [Fin.sum_univ_succ]
  ring

theorem binary_moment (d:ℕ)(y:Word 2 d)(z:ℝ):
    (∑ w:Word 2 d,z^binaryDiff y w)=(1+z)^d := by
  apply sum_hit_moment
  intro i
  simp only [Fin.sum_univ_two]
  generalize y i = a
  fin_cases a <;> simp; ring

theorem count_weight_bound {q d:ℕ}(S:Finset (Word q d))(f:Word q d→ℕ)(z c:ℝ)
    (hz:0≤z)(hc:∀ w∈S,c≤z^f w):
    (S.card:ℝ)*c≤∑ w:Word q d,z^f w := by
  calc
    (S.card:ℝ)*c = ∑ w∈S,c := by simp
    _ ≤ ∑ w∈S,z^f w := Finset.sum_le_sum hc
    _ ≤ ∑ w:Word q d,z^f w := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun w _ _=>pow_nonneg hz _)

def highWords (k:ℕ):Finset (Word 3 (12*k)) :=
  Finset.univ.filter (fun w=>5*k≤ternaryOnes w)

def lowWords (k:ℕ)(y:Word 2 (12*k)):Finset (Word 2 (12*k)) :=
  Finset.univ.filter (fun x=>binaryDiff y x<5*k)

theorem high_exp (k:ℕ):
    ((highWords k).card:ℝ)≤(6/7:ℝ)^k*(3:ℝ)^(12*k) := by
  have hb:=count_weight_bound (highWords k) ternaryOnes (4/3:ℝ) ((4/3:ℝ)^(5*k))
      (by norm_num) (fun w hw=>pow_le_pow_right₀ (by norm_num) ((Finset.mem_filter.mp hw).2))
  rw [ternary_moment] at hb
  apply (le_div_iff₀ (by positivity : 0<(4/3:ℝ)^(5*k))).2 at hb
  refine hb.trans ?_
  rw [pow_mul,pow_mul,pow_mul,←div_pow,←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  norm_num

theorem low_exp (k:ℕ)(y:Word 2 (12*k)):
    ((lowWords k y).card:ℝ)≤(6/7:ℝ)^k*(2:ℝ)^(12*k) := by
  have hb:=count_weight_bound (lowWords k y) (binaryDiff y) (3/4:ℝ) ((3/4:ℝ)^(5*k))
      (by norm_num) (fun w hw=>pow_le_pow_of_le_one (by norm_num) (by norm_num) ((Finset.mem_filter.mp hw).2.le))
  rw [binary_moment] at hb
  apply (le_div_iff₀ (by positivity : 0<(3/4:ℝ)^(5*k))).2 at hb
  refine hb.trans ?_
  rw [pow_mul,pow_mul,pow_mul,←div_pow,←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  norm_num

end RobustSumset
