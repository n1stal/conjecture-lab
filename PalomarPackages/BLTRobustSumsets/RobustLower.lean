module
public import Noise
@[expose] public section

open scoped BigOperators
namespace RobustSumset

def bitSumset {d:ℕ}(A B:Finset (Word 2 d)):Finset (Word 3 d) :=
  (A.product B).image (fun p=>bitSum p.1 p.2)

noncomputable def indic {q d:ℕ}(A:Finset (Word q d))(x:Word q d):ℝ :=
  if x∈A then 1 else 0

theorem indic_mean {q d:ℕ}(A:Finset (Word q d)):
    avg q d (indic A)=(A.card:ℝ)/(q:ℝ)^d := avg_ite q d A

theorem indic_variance {d:ℕ}(A:Finset (Word 2 d)):
    variance d (indic A)≤1/4 := by
  have he : (fun w=>(indic A w)^2)=indic A := by
    funext w
    unfold indic
    split <;> norm_num
  rw [variance,he]
  nlinarith [sq_nonneg (avg 2 d (indic A)-1/2)]

theorem indic_half {d:ℕ}(A:Finset (Word 2 d))(hA:2^d≤2*A.card):
    1/2≤avg 2 d (indic A) := by
  rw [indic_mean]
  apply (le_div_iff₀ (by positivity : 0<(2:ℝ)^d)).2
  have h : (2:ℝ)^d ≤ 2*(A.card:ℝ) := by exact_mod_cast hA
  linarith

theorem robust_bits (d:ℕ)(A B:Finset (Word 2 d))
    (hA:2^d≤2*A.card)(hB:2^d≤2*B.card):
    (3:ℝ)^d/6≤((bitSumset A B).card:ℝ) := by
  have h := noise_lower d (indic A) (indic B)
  have hvA := indic_variance A
  have hvB := indic_variance B
  have hmA := indic_half A hA
  have hmB := indic_half B hB
  have hp : (1/4:ℝ)≤avg 2 d (indic A)*avg 2 d (indic B) := by
    nlinarith [mul_le_mul hmA hmB (by norm_num : (0:ℝ)≤1/2) (by linarith : 0≤avg 2 d (indic A))]
  have hl : (1/6:ℝ)≤pair d (indic A) (indic B) := by linarith
  have huv : pair d (indic A) (indic B)≤avg 3 d (indic (bitSumset A B)) := by
    unfold pair
    rw [← joint_sum]
    apply joint_mono
    intro x y
    by_cases hx:x∈A <;> by_cases hy:y∈B
    · have hz:bitSum x y∈bitSumset A B:=Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩
      simp [indic,hx,hy,hz]
    · simp [indic,hx,hy]; split <;> norm_num
    · simp [indic,hx,hy]; split <;> norm_num
    · simp [indic,hx,hy]; split <;> norm_num
  rw [indic_mean] at huv
  have hh: (1/6:ℝ) ≤ ((bitSumset A B).card:ℝ)/(3:ℝ)^d := hl.trans huv
  have := (le_div_iff₀ (by positivity : 0<(3:ℝ)^d)).1 hh
  linarith

#print axioms robust_bits
end RobustSumset
