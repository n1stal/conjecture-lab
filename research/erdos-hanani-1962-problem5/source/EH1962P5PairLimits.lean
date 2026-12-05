module
public import EH1962P5PairCore
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.Normed.Group.InfiniteSum

@[expose] public section
noncomputable section
namespace ErdosHanani1962
open Filter Finset
open scoped BigOperators Classical Topology

/-- Ordinary Cesàro regularity, with the literal positive indexing of the paper. -/
theorem oneBasedMean_tendsto {u : ℕ→ℝ} {L : ℝ}
    (h : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n,u k)/(n:ℝ)) atTop (𝓝 L) := by
  have ht : Tendsto (fun k : ℕ => u (k+1)) atTop (𝓝 L) :=
    h.comp (tendsto_add_atTop_nat 1)
  have hc := ht.cesaro
  have he (n : ℕ) : (∑ k ∈ Finset.range n,u (k+1)) =
      ∑ k ∈ Finset.Icc 1 n,u k := by
    refine Finset.sum_bij (fun k _ => k+1) ?_ ?_ ?_ ?_
    · intro k hk
      have hkn := Finset.mem_range.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · intro k hk j hj he
      omega
    · intro k hk
      have hkn := Finset.mem_Icc.mp hk
      exact ⟨k-1,Finset.mem_range.mpr (by omega),by omega⟩
    · intros
      rfl
  apply hc.congr
  intro n
  rw [he n,div_eq_mul_inv,mul_comm]

/-- The signs at each of the two times of a selected label; only F has
equal signs, all other active pairs have opposite signs. -/
def PairMatches (ε : ℕ→ℝ) (η : ℕ→Bool) (F : Finset ℕ) : Prop :=
  ∀ j, PairLabel j →
    ε (j*j+1)=bitSign (η j) ∧
    ε (j*j)=(if j∈F then bitSign (η j) else -bitSign (η j))

def pairTarget (δ : ℕ→ℝ) (η : ℕ→Bool) (F : Finset ℕ) : ℝ :=
  2*(∑ j ∈ F,(j:ℝ)*bitSign (η j)) + ∑' j,bitSign (η j)*δ j

private theorem labelCutoff_tendsto : Tendsto (fun n : ℕ => Nat.sqrt (n-1)+1)
    atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (b*b+1)] with n hn
  have hb : b*b≤n-1 := by omega
  have h := Nat.le_sqrt.mpr hb
  omega

private theorem done_contains_eventually {F : Finset ℕ}
    (hF : ∀ j∈F,PairLabel j) :
    ∀ᶠ n : ℕ in atTop, F⊆doneLabels n := by
  filter_upwards [eventually_ge_atTop (F.sup (fun j => j*j+1))] with n hn
  intro j hj
  exact (mem_doneLabels j n).mpr
    ⟨hF j hj,(Finset.le_sup (f:=fun j : ℕ => j*j+1) hj).trans hn⟩

private theorem first_contains_eventually {F : Finset ℕ}
    (hF : ∀ j∈F,PairLabel j) :
    ∀ᶠ n : ℕ in atTop, F⊆firstLabels n := by
  filter_upwards [done_contains_eventually hF] with n hn
  intro j hj
  have h := (mem_doneLabels j n).mp (hn hj)
  exact (mem_firstLabels j n).mpr ⟨h.1,by omega⟩

private theorem sum_if_membership {F S : Finset ℕ} (hFS : F⊆S) (g : ℕ→ℝ) :
    (∑ j ∈ S,if j∈F then g j else 0)=∑ j ∈ F,g j := by
  have hf : S.filter (fun j=>j∈F)=F := by
    ext j
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun h=>⟨hFS h,h⟩⟩
  rw [← Finset.sum_filter,hf]

private theorem completed_perturbation_sum (δ : ℕ→ℝ) (η : ℕ→Bool)
    (hδoff : ∀ j,¬PairLabel j→δ j=0) (n : ℕ) :
    (∑ j ∈ doneLabels n,bitSign (η j)*δ j) =
      ∑ j ∈ Finset.range (Nat.sqrt (n-1)+1),bitSign (η j)*δ j := by
  unfold doneLabels firstLabels
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : PairLabel j
  · simp [h]
  · simp [h,hδoff j h]

/-- Completed-pair sums converge to the actual absolutely convergent signed
perturbation sum plus the finite mismatch offset. -/
theorem completedBaseline_tendsto {δ ε : ℕ→ℝ} {η : ℕ→Bool} {F : Finset ℕ}
    (hs : Summable fun j=>|δ j|) (hδoff : ∀ j,¬PairLabel j→δ j=0)
    (hF : ∀ j∈F,PairLabel j) (hm : PairMatches ε η F) :
    Tendsto (completedBaseline δ ε) atTop (𝓝 (pairTarget δ η F)) := by
  have hsum : Summable (fun j=>bitSign (η j)*δ j) := by
    apply Summable.of_norm_bounded hs
    intro j
    rw [Real.norm_eq_abs,abs_mul,bitSign_abs,one_mul]
  have hl := hsum.hasSum.tendsto_sum_nat.comp labelCutoff_tendsto
  have hlim := (tendsto_const_nhds
    (x:=2*(∑ j ∈ F,(j:ℝ)*bitSign (η j)))).add hl
  change Tendsto (fun n : ℕ =>
    2*(∑ j ∈ F,(j:ℝ)*bitSign (η j)) +
    (∑ j ∈ Finset.range (Nat.sqrt (n-1)+1),bitSign (η j)*δ j))
    atTop (𝓝 (pairTarget δ η F)) at hlim
  apply hlim.congr'
  filter_upwards [done_contains_eventually hF] with n hn
  have he :
      completedBaseline δ ε n =
        2*(∑ j ∈ doneLabels n,if j∈F then (j:ℝ)*bitSign (η j) else 0)+
          ∑ j ∈ doneLabels n,bitSign (η j)*δ j := by
    unfold completedBaseline
    calc
      _ = ∑ j ∈ doneLabels n,
          (2*(if j∈F then (j:ℝ)*bitSign (η j) else 0)+bitSign (η j)*δ j) := by
        apply Finset.sum_congr rfl
        intro j hj
        have h := hm j ((mem_doneLabels j n).mp hj).1
        rw [h.1,h.2]
        by_cases hf : j∈F
        · simp only [ite_eq_left hf]; ring
        · simp only [ite_eq_right hf]; ring
      _ = _ := by rw [Finset.sum_add_distrib,Finset.mul_sum]
  rw [he,sum_if_membership hn,completed_perturbation_sum δ η hδoff]

theorem baselineMean_tendsto {δ ε : ℕ→ℝ} {η : ℕ→Bool} {F : Finset ℕ}
    (hs : Summable fun j=>|δ j|) (hδoff : ∀ j,¬PairLabel j→δ j=0)
    (hF : ∀ j∈F,PairLabel j) (hm : PairMatches ε η F) :
    Tendsto (baselineMean δ ε) atTop (𝓝 (pairTarget δ η F)) :=
  oneBasedMean_tendsto (completedBaseline_tendsto hs hδoff hF hm)

/-- The finite mismatches change the weighted excursion relation only by
a fixed numerator divided by the time index, hence vanish in the limit. -/
theorem excursion_plus_weighted_tendsto {ε : ℕ→ℝ} {η : ℕ→Bool} {F : Finset ℕ}
    (hF : ∀ j∈F,PairLabel j) (hm : PairMatches ε η F) :
    Tendsto (fun n => excursionMean ε n+weightedMean η n) atTop (𝓝 0) := by
  let C : ℝ := 2*(∑ j ∈ F,(j:ℝ)*bitSign (η j))
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun n : ℕ => C/(n:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_const_nhds (x:=C)).mul hi
  apply hc.congr'
  filter_upwards [first_contains_eventually hF] with n hn
  have he :
      (∑ j ∈ firstLabels n, ε (j*j)*(j:ℝ)) =
        -(∑ j ∈ firstLabels n,(j:ℝ)*bitSign (η j))+
          2*(∑ j ∈ firstLabels n,if j∈F then (j:ℝ)*bitSign (η j) else 0) := by
    calc
      _ = ∑ j ∈ firstLabels n,
          (-((j:ℝ)*bitSign (η j))+2*(if j∈F then (j:ℝ)*bitSign (η j) else 0)) := by
        apply Finset.sum_congr rfl
        intro j hj
        have h := hm j ((mem_firstLabels j n).mp hj).1
        rw [h.2]
        by_cases hf : j∈F
        · simp only [ite_eq_left hf]; ring
        · simp only [ite_eq_right hf]; ring
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_neg_distrib,Finset.mul_sum]
  unfold excursionMean weightedMean
  change C/(n:ℝ) =
    (∑ j ∈ firstLabels n,ε (j*j)*(j:ℝ))/(n:ℝ)+
      (∑ j ∈ firstLabels n,(j:ℝ)*bitSign (η j))/(n:ℝ)
  rw [he,sum_if_membership hn]
  unfold C
  ring

end ErdosHanani1962
