import RecoveredRankBudget
import RecoveredRankFlow
import RecoveredLinearPlane
open Real FranklEntropy Set
open scoped BigOperators
noncomputable section
namespace FranklRecovery.Features
open Rank
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000

/-- The exactly fourteen scalar prices certify convex-order increases, not
just changes in native entropy. -/
theorem all_probes_convex (i:Fin 14):ConvexOn ℝ (Icc 0 1) (fun x=>probes x i):=by
  have cv:Convex ℝ (Icc (0:ℝ) 1):=convex_Icc _ _
  by_cases h:i.val<12
  · let c:ℝ:=(hingeAnchorRaw ⟨i.val,h⟩:ℝ)/100
    have e : (fun x=>probes x i)=(fun x:ℝ=>max 0 (x-c)):=funext (fun x=>by simp only [probes,h,dite_true,c])
    rw [e]
    refine ⟨cv,?_⟩
    intro x hx y hy a b ha hb hab
    change max 0 (a*x+b*y-c) ≤ a*max 0 (x-c)+b*max 0 (y-c)
    apply max_le
    · exact add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _))
    · have h1:=mul_le_mul_of_nonneg_left (le_max_right 0 (x-c)) ha
      have h2:=mul_le_mul_of_nonneg_left (le_max_right 0 (y-c)) hb
      have h3:=congrArg (fun v:ℝ=>v*c) hab
      change (a+b)*c=1*c at h3
      linarith only [h1,h2,h3]
  by_cases e:i.val=12
  · have he:(fun x=>probes x i)=(fun x:ℝ=>log 2-binEntropy x):=funext (fun x=>by rw [probes,dite_eq_right h,ite_eq_left e])
    rw [he]
    refine ⟨cv,?_⟩
    intro x hx y hy a b ha hb hab
    have H:=Real.strictConcave_binEntropy.concaveOn.2 hx hy ha hb hab
    change a*binEntropy x+b*binEntropy y ≤ binEntropy (a*x+b*y) at H
    change log 2-binEntropy (a*x+b*y) ≤ a*(log 2-binEntropy x)+b*(log 2-binEntropy y)
    have ht:=congrArg (fun t:ℝ=>t*log 2) hab
    change (a+b)*log 2=1*log 2 at ht
    linarith only [H,ht]
  · simp only [probes,h,dite_false,e,ite_false]
    exact (convexOn_pow (𝕜:=ℝ) 2).subset (fun x hx=>hx.1) cv

variable {V:Type}[Fintype V][Nonempty V]

theorem core_probe_rank_eq {n r:ℕ}(P:Law V)(read:V→Fin n→Bool)(tail:V→Fin r→Bool)
    (j:Fin n)(i:Fin 14):
    coreRank P read tail (fun X=>X.probes i) j=meanRankProfile P read j (fun x=>probes x i):=by
  unfold coreRank oavg meanRankProfile
  rw [Fintype.card_perm,Fintype.card_fin]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  change nativeFeatureMean (push P (fullOrder read tail σ)) (j.castAdd r) (fun x=>probes x i)=_
  rw [nativeFeatureMean_as_moment]
  unfold permutationProfile
  have b:bit (fullOrder read tail σ) (j.castAdd r)=bit (orderRead read σ) j:=by
    funext v
    simp [bit,orderRead]
  have u:history (fullOrder read tail σ) (j.castAdd r)=history (orderRead read σ) j:=by
    funext v l
    unfold history orderRead
    let k:Fin n:=⟨l.val,lt_trans l.isLt j.isLt⟩
    rw [show l.castLT (lt_trans l.isLt (j.castAdd r).isLt)=k.castAdd r from Fin.ext rfl,fullOrder_core]
    rfl
  rw [b,u]

def probeDensity {r:ℕ}(n:ℕ)(P:Law V)(read:V→Fin (n+1)→Bool)(tail:V→Fin r→Bool)
    (i:Fin 14)(t:ℝ):ℝ:=∑j:Fin (n+1),dens n j.val t*coreRank P read tail (fun X=>X.probes i) j

theorem probeDensity_eq {r:ℕ}(n:ℕ)(P:Law V)(read:V→Fin (n+1)→Bool)(tail:V→Fin r→Bool)
    (i:Fin 14)(t:ℝ):
    probeDensity n P read tail i t=(n+1:ℕ)*rankMix n (fun j=>meanRankProfile P read j (fun x=>probes x i)) t:=by
  unfold probeDensity rankMix dens
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [core_probe_rank_eq]; ring

theorem probeDensity_continuous {r:ℕ}(n:ℕ)(P:Law V)(read:V→Fin (n+1)→Bool)(tail:V→Fin r→Bool)
    (i:Fin 14):Continuous (probeDensity n P read tail i):=by
  simp_rw [show probeDensity n P read tail i=(fun t=>(n+1:ℕ)*rankMix n
    (fun j=>meanRankProfile P read j (fun x=>probes x i)) t) from funext (probeDensity_eq n P read tail i)]
  exact continuous_const.mul (rankMix_continuous _ _)

theorem probeDensity_monotone {r:ℕ}(n:ℕ)(P:Law V)(read:V→Fin (n+1)→Bool)(tail:V→Fin r→Bool)
    (i:Fin 14):MonotoneOn (probeDensity n P read tail i) (Icc 0 1):=by
  intro a ha b hb hab
  rw [probeDensity_eq,probeDensity_eq]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact rankMix_monotone n _ (meanRankProfile_monotone P read _ (all_probes_convex i)) ha hb hab

#print axioms all_probes_convex
#print axioms core_probe_rank_eq
#print axioms probeDensity_monotone
end FranklRecovery.Features

