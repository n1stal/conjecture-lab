module
public import ESWeakP7Anticoncentration
public import ESWeakP7Geometry
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace ErdosSos1986.P7
open Finset
open scoped Classical

/-- The actual weighted majority family, with a threshold in the sign-sum
scale (twice the random subset weight minus the total weight). -/
def weightedFamily (m : ℕ) (a : ℚ) : Finset (Finset (Vertex m)) :=
  univ.filter (fun X => 2*weightSum X > weightSum (univ : Finset (Vertex m))+a)

lemma squareWeightSum (m : ℕ) : (∑ v : Vertex m, ((weight v : ℚ):ℝ)^2) = m := by
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ _i : Fin m, (1:ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      have h : 16*(firstLevel+i.val) = 8*(firstLevel+i.val)*2 := by omega
      simp [weight, level, h, pow_mul] <;> field_simp <;> norm_num
    _ = _ := by simp

private lemma weightSignedReal (m : ℕ) (X : Finset (Vertex m)) :
    signedSubset univ (fun v : Vertex m => ((weight v : ℚ):ℝ)) X =
      ((2*weightSum X - weightSum (univ : Finset (Vertex m)) : ℚ):ℝ) := by
  simp [signedSubset,weightSum]

private lemma weighted_complement (m : ℕ) (X : Finset (Vertex m)) :
    weightSum X + weightSum Xᶜ = weightSum (univ : Finset (Vertex m)) := by
  exact Finset.sum_add_sum_compl X _

theorem weighted_family_criterion (m t : ℕ) (a : ℚ) (ht : 0<t) (ha : 1≤a)
    (hv : (8:ℝ)*(4*(t:ℝ))^3*(a:ℝ)^2 ≤ m) :
    t*2^Fintype.card (Vertex m) ≤ 2*t*(weightedFamily m a).card+2^Fintype.card (Vertex m) := by
  classical
  let w := fun v : Vertex m => ((weight v : ℚ):ℝ)
  let M := smallBall univ w (a:ℝ)
  let B : Finset (Finset (Vertex m)) := univ.filter (fun X =>
    2*weightSum X < weightSum (univ : Finset (Vertex m))-a)
  have hw (v : Vertex m) : |w v| ≤ 1 := by
    have hu : weight v ≤ 1 := by
      unfold weight
      exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
    have hpos : (0:ℝ) ≤ w v := by
      dsimp [w]; exact_mod_cast (weight_pos v).le
    rw [abs_of_nonneg hpos]
    dsimp [w]; exact_mod_cast hu
  have sm := weighted_sign_small_ball (univ : Finset (Vertex m)) w
    (a := (a:ℝ)) (h := 4*t) (by exact_mod_cast ha) (by omega)
    (fun v _ => hw v) (by
      change 8*((4*t:ℕ):ℝ)^3*(a:ℝ)^2 ≤ ∑ v : Vertex m, ((weight v:ℚ):ℝ)^2
      rw [squareWeightSum]
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hv)
  have hsmall : (4*t)*M.card ≤ 4*2^Fintype.card (Vertex m) := by simpa [M] using sm
  have hneg : B.card ≤ (weightedFamily m a).card := by
    apply Finset.card_le_card_of_injOn (fun X : Finset (Vertex m) => Xᶜ)
    · intro X hX
      have hh := (Finset.mem_filter.mp (show X ∈ B from hX)).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      linarith [weighted_complement m X]
    · intro X _ Y _ he
      simpa using congrArg (fun Z : Finset (Vertex m) => Zᶜ) he
  have cover : (univ : Finset (Finset (Vertex m))) ⊆ (weightedFamily m a ∪ B) ∪ M := by
    intro X _
    by_cases h : weightSum (univ : Finset (Vertex m))+a < 2*weightSum X
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    by_cases h' : 2*weightSum X < weightSum (univ : Finset (Vertex m))-a
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩))
    apply Finset.mem_union_right
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ X), ?_⟩
    change |signedSubset univ (fun v : Vertex m => ((weight v : ℚ):ℝ)) X| ≤ (a:ℝ)
    rw [weightSignedReal]
    have hq : |2*weightSum X-weightSum (univ : Finset (Vertex m))| ≤ a :=
      abs_le.mpr ⟨by linarith [le_of_not_gt h'], by linarith [le_of_not_gt h]⟩
    exact_mod_cast hq
  have hcount : 2^Fintype.card (Vertex m) ≤ 2*(weightedFamily m a).card + M.card := by
    have hC:=Finset.card_le_card cover
    have h1:=Finset.card_union_le (weightedFamily m a) B
    have h2:=Finset.card_union_le (weightedFamily m a ∪ B) M
    simp only [Finset.card_univ, Fintype.card_finset] at hC
    omega
  rw [Nat.mul_assoc] at hsmall
  have hfin : t*M.card ≤ 2^Fintype.card (Vertex m) := by omega
  have hh:=Nat.mul_le_mul_left t hcount
  nlinarith only [hh,hfin]

theorem weighted_family_large (t : ℕ) (ht : 0<t) :
    ∃ m : ℕ, t≤m ∧
      t*2^Fintype.card (Vertex m) ≤ 2*t*(weightedFamily m
        (512*((Nat.log2 (firstLevel+m) : ℚ)+1))).card + 2^Fintype.card (Vertex m) := by
  let h := 4*t
  let k := firstLevel+256*h
  let m := 2^k
  have hk : firstLevel ≤ k := by dsimp [k]; omega
  have hk2 : 2≤k := by unfold firstLevel at hk; omega
  have hk1 : 1≤k := by omega
  have hkm5 : k^5 ≤ m := fifth_le_pow hk
  have hkm : k≤m := (show k≤k^5 by simpa using (Nat.pow_le_pow_right hk1 (show 1≤5 by decide))).trans hkm5
  have hs : firstLevel+m ≤ 2^(k+1) := by
    rw [pow_succ]; change firstLevel + m ≤ m*2; omega
  have hlog : Nat.log2 (firstLevel+m) ≤ k+1 := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_mono_right (b:=2) hs).trans_eq (Nat.log_pow (by decide) _)
  have hbase : 256*h≤k := by dsimp [k]; omega
  have hpow : (256*h)^3 ≤ k^3 := Nat.pow_le_pow_left hbase 3
  have hlog2 : (Nat.log2 (firstLevel+m)+1)^2 ≤ (2*k)^2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hco : 8 * h^3 * (512*(Nat.log2 (firstLevel+m)+1))^2 ≤ m := by
    calc
      _ = 8*512^2*h^3*(Nat.log2 (firstLevel+m)+1)^2 := by ring
      _ ≤ 8*512^2*h^3*(2*k)^2 := Nat.mul_le_mul_left _ hlog2
      _ ≤ (256*h)^3*k^2 := by ring_nf; omega
      _ ≤ k^3*k^2 := Nat.mul_le_mul_right _ hpow
      _ = k^5 := by ring
      _ ≤ _ := hkm5
  refine ⟨m, ?_, weighted_family_criterion m t _ ht ?_ ?_⟩
  · have hh : t≤h := by dsimp [h]; omega
    omega
  · have hh : (0:ℚ) ≤ Nat.log2 (firstLevel+m) := by positivity
    linarith
  · dsimp [h] at hco
    exact_mod_cast hco

end ErdosSos1986.P7
