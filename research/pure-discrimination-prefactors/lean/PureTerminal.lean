module
public import PurePrior

@[expose] public section
noncomputable section
namespace PurePrefactor
open scoped BigOperators
open Finset
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false

lemma sum_square_split {ι:Type*}[DecidableEq ι](S:Finset ι)(a:ι→ℝ):
    (∑i∈S,a i)^2=(∑i∈S,(a i)^2)+
      ∑i∈S,∑j∈S,if i≠j then a i*a j else 0 := by
  rw [pow_two,sum_mul]
  simp_rw [mul_sum]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have h1:(∑j∈S,a i*a j)=(∑j∈S.erase i,a i*a j)+a i*a i :=
    (sum_erase_add _ _ hi).symm
  have h2:(∑j∈S,if i≠j then a i*a j else 0)=∑j∈S.erase i,a i*a j := by
    rw [←sum_erase_add _ _ hi]
    simp only [ne_eq,eq_self,not_true_eq_false,ite_false,add_zero]
    apply sum_congr rfl
    intro j hj
    rw [ite_eq_left (Ne.symm (ne_of_mem_erase hj))]
  rw [h1,h2]
  ring

variable {m:ℕ}[NeZero m]

lemma rest_square_eq {p:Prior m}(hp:PositivePrior p):
    restRoot p^2=mapError p+
      ∑i∈(univ:Finset (Fin m)).erase (winner p),
        ∑j∈(univ:Finset (Fin m)).erase (winner p),
          if i≠j then Real.sqrt (p i)*Real.sqrt (p j) else 0 := by
  unfold restRoot
  rw [sum_square_split,mapError_sum]
  simp_rw [Real.sq_sqrt (hp _)]

lemma minor_fourth_le {p:Prior m}(hp:PositivePrior p):
    (∑i∈(univ:Finset (Fin m)).erase (winner p),
      ∑j∈(univ:Finset (Fin m)).erase (winner p),
        if i≠j then fourth (p i) (p j) else 0)≤2*G p := by
  have h:=pairTotal_split (fun i j:Fin m=>fourth (p i) (p j)) (winner p)
    (fun _ _=>fourth_sym _ _)
  have hn:0≤∑i∈(univ:Finset (Fin m)).erase (winner p),fourth (p (winner p)) (p i) :=
    sum_nonneg fun i _=>fourth_nonneg (hp _) (hp _)
  unfold G
  linarith

lemma minor_double_mass (p:Prior m):
    (∑i∈(univ:Finset (Fin m)).erase (winner p),
      ∑j∈(univ:Finset (Fin m)).erase (winner p),(p i+p j)) =
      2*(((univ:Finset (Fin m)).erase (winner p)).card:ℝ)*mapError p := by
  let S:Finset (Fin m):=univ.erase (winner p)
  rw [mapError_sum]
  change (∑i∈S,∑j∈S,(p i+p j))=2*(S.card:ℝ)*(∑i∈S,p i)
  simp_rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  rw [←mul_sum]
  ring

lemma minor_cross_bound {p:Prior m}(hp:PositivePrior p){δ:ℝ}(hd:0<δ):
    (∑i∈(univ:Finset (Fin m)).erase (winner p),
      ∑j∈(univ:Finset (Fin m)).erase (winner p),
          if i≠j then Real.sqrt (p i)*Real.sqrt (p j) else 0)≤
      2*δ*(m:ℝ)*mapError p+2*δ⁻¹^3*G p := by
  let S:Finset (Fin m):=univ.erase (winner p)
  let W:ℝ:=∑i∈S,∑j∈S,if i≠j then fourth (p i) (p j) else 0
  have h1:(∑i∈S,∑j∈S,if i≠j then Real.sqrt (p i)*Real.sqrt (p j) else 0)≤
      ∑i∈S,∑j∈S,(δ*(p i+p j)+δ⁻¹^3*(if i≠j then fourth (p i) (p j) else 0)) := by
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    by_cases h:i≠j
    · simpa [h] using root_le_delta_fourth (hp i) (hp j) hd
    · simp only [h,ite_false,mul_zero,add_zero]
      exact mul_nonneg hd.le (add_nonneg (hp i) (hp j))
  have he:(∑i∈S,∑j∈S,(δ*(p i+p j)+δ⁻¹^3*(if i≠j then fourth (p i) (p j) else 0)))=
      δ*(∑i∈S,∑j∈S,(p i+p j))+δ⁻¹^3*W := by
    unfold W
    simp_rw [sum_add_distrib,←mul_sum]
    simp_rw [sum_add_distrib]
  rw [he] at h1
  have hm:=minor_double_mass p
  change (∑i∈S,∑j∈S,(p i+p j))=2*(S.card:ℝ)*mapError p at hm
  rw [hm] at h1
  have hcNat:S.card≤m:=by
    change ((univ:Finset (Fin m)).erase (winner p)).card≤m
    rw [card_erase_of_mem (mem_univ (winner p)),card_univ,Fintype.card_fin]
    exact Nat.sub_le _ _
  have hc:(S.card:ℝ)≤m:=by exact_mod_cast hcNat
  have hW:W≤2*G p:=minor_fourth_le hp
  have h2:=mul_le_mul_of_nonneg_right hc (mapError_nonneg hp)
  have h3:=mul_le_mul_of_nonneg_left h2 (show 0≤2*δ by positivity)
  have h4:=mul_le_mul_of_nonneg_left hW (show 0≤δ⁻¹^3 by positivity)
  change (∑i∈S,∑j∈S,if i≠j then Real.sqrt (p i)*Real.sqrt (p j) else 0)≤_
  nlinarith only [h1,h3,h4]

/-- Terminal comparison with a freely small loss on the second-moment
coefficient and a fixed fourth-moment coefficient. This exact inequality
is enough for the asymptotic argument, without a real-rpow Hölder proof. -/
theorem terminal_T_bound {p:Prior m}(hp:PositivePrior p){δ:ℝ}(hd:0<δ):
    T p≤(1+4*δ*(m:ℝ))*C p+(4+2*δ⁻¹^3)*G p := by
  have h0:=T_le_restSquare hp
  rw [rest_square_eq hp] at h0
  have h1:=minor_cross_bound hp hd
  have h2:=map_le_C_fourG hp
  have h3:=map_le_two_C hp
  have h4:=mul_le_mul_of_nonneg_left h3 (show 0≤2*δ*(m:ℝ) by positivity)
  nlinarith only [h0,h1,h2,h4]

#print axioms terminal_T_bound
end PurePrefactor
end

