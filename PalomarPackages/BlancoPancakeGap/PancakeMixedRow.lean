module

public import PancakeSegments

@[expose] public section

-- These seven options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

namespace Pancake
open scoped BigOperators
open Finset Complex
noncomputable section
variable {n : ℕ}

def orderedRow (v : Fin n → ℂ) (a b : Fin n) (s : ℂ) : ℂ :=
  let d := b.val-a.val
  let gap := gapIndex a b
  let T := -v a.rev+s*v gap
  ∑ k : Fin n, if k.val<a.val then 0 else
    if k.val<b.val then T+s*v (segReflect a.val b.val (n-d) k)-
      v (segReflect a.val b.val a.val k)
    else T-v (segReflect b.val n b.val k)-s*v gap

theorem gapIndex_ordered_val (a b : Fin n) (hab:a.val<b.val) :
    (gapIndex a b).val=b.val-a.val-1 := by simp [gapIndex,Nat.max_eq_right (Nat.le_of_lt hab),
      Nat.min_eq_left (Nat.le_of_lt hab)]

theorem naturalMat_neg_one_segment (v : Fin n → ℂ) (i : Fin n) :
    naturalMat (-1) v i = ((i.val+1:ℕ):ℂ)*v i +
      ∑ j ∈ segment n (n-1-i.val) n, v j := by
  unfold naturalMat
  rw [←sum_filter]
  have hset : (univ.filter (fun j : Fin n => n-1 ≤ i.val+j.val))=segment n (n-1-i.val) n := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_segment]
    have := i.isLt
    have := j.isLt
    omega
  rw [hset]
  simp

theorem orderedRow_eq (v : Fin n → ℂ) (a b : Fin n) (s : ℂ) (hab:a.val<b.val) :
    orderedRow v a b s = -naturalMat (-1) v a.rev+s*naturalMat (-1) v (gapIndex a b) := by
  let d := b.val-a.val
  let gap := gapIndex a b
  let T := -v a.rev+s*v gap
  have ha := a.isLt
  have hb := b.isLt
  have hd : 0<d := by dsimp [d]; omega
  have hg : gap.val=d-1 := gapIndex_ordered_val a b hab
  have hsplit : orderedRow v a b s =
      (∑ k ∈ segment n a.val b.val, (T+s*v (segReflect a.val b.val (n-d) k)-
        v (segReflect a.val b.val a.val k))) +
      (∑ k ∈ segment n b.val n, (T-v (segReflect b.val n b.val k)-s*v gap)) := by
    unfold orderedRow
    simp only
    rw [segment,segment,sum_filter,sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    have hk' := k.isLt
    change (if k.val<a.val then 0 else if k.val<b.val then
      T+s*v (segReflect a.val b.val (n-d) k)-v (segReflect a.val b.val a.val k)
      else T-v (segReflect b.val n b.val k)-s*v gap) = _
    split_ifs <;> simp_all <;> omega
  rw [hsplit]
  simp only [sum_sub_distrib,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
  rw [sum_reflect_segment a.val b.val (n-d) (by omega) (by omega) (by dsimp[d];omega),
      sum_reflect_segment a.val b.val a.val (by omega) (by omega) (by omega),
      sum_reflect_segment b.val n b.val (by omega) (by omega) (by omega),
      segment_card a.val b.val (by omega) (by omega),
      segment_card b.val n (by omega) (by omega)]
  have h1 : n-d+(b.val-a.val)=n := by dsimp[d];omega
  have h2 : a.val+(b.val-a.val)=b.val := by omega
  have h3 : b.val+(n-b.val)=n := by omega
  rw [h1,h2,h3]
  rw [naturalMat_neg_one_segment,naturalMat_neg_one_segment]
  have hpart := segment_union (n:=n) a.val b.val n (by omega) (by omega)
  have hD := segment_disjoint (n:=n) a.val b.val n
  have hS : (∑ j ∈ segment n a.val n, v j) =
      (∑ j ∈ segment n a.val b.val, v j)+(∑ j ∈ segment n b.val n,v j) := by
    rw [hpart,sum_union hD]
  have hra : n-1-a.rev.val=a.val := by rw [Fin.val_rev]; omega
  have hrg : n-1-gap.val=n-d := by omega
  change _ = -(((a.rev.val+1:ℕ):ℂ)*v a.rev+
      ∑ j ∈ segment n (n-1-a.rev.val) n, v j) +
      s*(((gap.val+1:ℕ):ℂ)*v gap+∑ j ∈ segment n (n-1-gap.val) n,v j)
  rw [hra,hrg,hS]
  have hca : a.rev.val+1=n-a.val := by rw [Fin.val_rev]; omega
  have hcg : gap.val+1=d := by omega
  rw [hca,hcg]
  dsimp [T]
  have he : n-a.val=(b.val-a.val)+(n-b.val) := by omega
  rw [he]
  have hd' : d=b.val-a.val := rfl
  rw [hd']
  push_cast
  ring

end
end Pancake

namespace Pancake
open scoped BigOperators
open Finset Complex
noncomputable section
variable {n : ℕ}

theorem gapIndex_symm (p q : Fin n) : gapIndex p q=gapIndex q p := by
  apply Fin.ext
  simp [gapIndex,max_comm,min_comm]

theorem mixedVec_short_lt (v : Fin n → ℂ) (p q : Fin n) (h:p.val<q.val) :
    mixedVec v p q = -v p.rev-v (gapIndex p q) := by
  have hle : p≤q := Nat.le_of_lt h
  simp [mixedVec,min_eq_left hle,orient,h,sub_eq_add_neg]

theorem mixedVec_short_gt (v : Fin n → ℂ) (p q : Fin n) (h:q.val<p.val) :
    mixedVec v p q = -v q.rev+v (gapIndex q p) := by
  have hle : q≤p := Nat.le_of_lt h
  simp [mixedVec,min_eq_right hle,orient,Nat.not_lt_of_ge (Nat.le_of_lt h),gapIndex_symm p q]

theorem cross_order (a b k : Fin n) (hab:a.val<b.val)
    (ha:a.val≤k.val) (hb:k.val<b.val) :
    (reverseAt k a).val<b.val := by rw [reverseAt_val_le _ _ ha]; omega

theorem cross_rev_index (a b k : Fin n) (hab:a.val<b.val)
    (ha:a.val≤k.val) (hb:k.val<b.val) :
    (reverseAt k a).rev=segReflect a.val b.val (n-(b.val-a.val)) k := by
  apply Fin.ext
  rw [Fin.val_rev,reverseAt_val_le _ _ ha,
    segReflect_val _ _ _ (by omega) (by have:=b.isLt; omega) _ ((mem_segment _ _ _).mpr ⟨ha,hb⟩)]
  have := b.isLt
  omega

theorem cross_gap_index (a b k : Fin n) (hab:a.val<b.val)
    (ha:a.val≤k.val) (hb:k.val<b.val) :
    gapIndex (reverseAt k a) b=segReflect a.val b.val a.val k := by
  apply Fin.ext
  rw [gapIndex_ordered_val _ _ (cross_order a b k hab ha hb),reverseAt_val_le _ _ ha,
    segReflect_val _ _ _ (by omega) (by have:=b.isLt;omega) _ ((mem_segment _ _ _).mpr ⟨ha,hb⟩)]
  omega

theorem both_order (a b k : Fin n) (hab:a.val<b.val) (hb:b.val≤k.val) :
    (reverseAt k b).val<(reverseAt k a).val := by
  rw [reverseAt_val_le _ _ hb,reverseAt_val_le _ _ (by omega)]
  omega

theorem both_rev_index (b k : Fin n) (hb:b.val≤k.val) :
    (reverseAt k b).rev=segReflect b.val n b.val k := by
  apply Fin.ext
  rw [Fin.val_rev,reverseAt_val_le _ _ hb,
    segReflect_val _ _ _ (by have:=b.isLt;omega) (by have:=b.isLt;omega) _
      ((mem_segment _ _ _).mpr ⟨hb,k.isLt⟩)]
  have := k.isLt
  omega

theorem both_gap_index (a b k : Fin n) (hab:a.val<b.val) (hb:b.val≤k.val) :
    gapIndex (reverseAt k b) (reverseAt k a)=gapIndex a b := by
  apply Fin.ext
  rw [gapIndex_ordered_val _ _ (both_order a b k hab hb),gapIndex_ordered_val _ _ hab,
    reverseAt_val_le _ _ (by omega),reverseAt_val_le _ _ hb]
  omega

def mixedPairLap (v : Fin n → ℂ) (p q : Fin n) : ℂ :=
  ∑ k : Fin n, (mixedVec v p q -
    (if p.val≤k.val then (-1:ℂ) else 1)*mixedVec v (reverseAt k p) (reverseAt k q))

theorem mixedPairLap_ordered_lt (v : Fin n → ℂ) (p q : Fin n) (hpq:p.val<q.val) :
    mixedPairLap v p q = orderedRow v p q (-1) := by
  unfold mixedPairLap orderedRow
  simp only
  apply sum_congr rfl
  intro k hk
  by_cases h1 : k.val<p.val
  · have h2 : k.val<q.val := by omega
    have hp : reverseAt k p=p := Fin.ext (reverseAt_val_gt k p h1)
    have hq : reverseAt k q=q := Fin.ext (reverseAt_val_gt k q h2)
    rw [hp,hq,ite_eq_right (Nat.not_le.mpr h1),ite_eq_left h1,one_mul,sub_self]
  · have hp : p.val≤k.val := Nat.le_of_not_gt h1
    rw [ite_eq_right h1,ite_eq_left hp]
    by_cases h2 : k.val<q.val
    · rw [ite_eq_left h2]
      have hq : reverseAt k q=q := Fin.ext (reverseAt_val_gt k q h2)
      rw [hq,mixedVec_short_lt v p q hpq,
        mixedVec_short_lt v (reverseAt k p) q (cross_order p q k hpq hp h2),
        cross_rev_index p q k hpq hp h2,cross_gap_index p q k hpq hp h2]
      ring
    · have hq : q.val≤k.val := Nat.le_of_not_gt h2
      rw [ite_eq_right h2,mixedVec_short_lt v p q hpq,
        mixedVec_short_gt v (reverseAt k p) (reverseAt k q) (both_order p q k hpq hq),
        both_rev_index q k hq,both_gap_index p q k hpq hq]
      ring

theorem mixedPairLap_ordered_gt (v : Fin n → ℂ) (p q : Fin n) (hpq:q.val<p.val) :
    mixedPairLap v p q = orderedRow v q p 1 := by
  unfold mixedPairLap orderedRow
  simp only
  apply sum_congr rfl
  intro k hk
  by_cases h1 : k.val<q.val
  · have h2 : k.val<p.val := by omega
    have hp : reverseAt k p=p := Fin.ext (reverseAt_val_gt k p h2)
    have hq : reverseAt k q=q := Fin.ext (reverseAt_val_gt k q h1)
    rw [hp,hq,ite_eq_right (Nat.not_le.mpr h2),ite_eq_left h1,one_mul,sub_self]
  · have hq : q.val≤k.val := Nat.le_of_not_gt h1
    rw [ite_eq_right h1]
    by_cases h2 : k.val<p.val
    · rw [ite_eq_left h2,ite_eq_right (Nat.not_le.mpr h2)]
      have hp : reverseAt k p=p := Fin.ext (reverseAt_val_gt k p h2)
      rw [hp,mixedVec_short_gt v p q hpq,
        mixedVec_short_gt v p (reverseAt k q) (cross_order q p k hpq hq h2),
        cross_rev_index q p k hpq hq h2,cross_gap_index q p k hpq hq h2]
      ring
    · have hp : p.val≤k.val := Nat.le_of_not_gt h2
      rw [ite_eq_right h2,ite_eq_left hp,mixedVec_short_gt v p q hpq,
        mixedVec_short_lt v (reverseAt k p) (reverseAt k q) (both_order q p k hpq hp),
        both_rev_index p k hp,both_gap_index q p k hpq hp]
      ring

theorem mixedPair_intertwine (v : Fin n → ℂ) (p q : Fin n) (h:p≠q) :
    mixedPairLap v p q=mixedVec (naturalMat (-1) v) p q := by
  have hn : p.val≠q.val := fun he => h (Fin.ext he)
  rcases lt_or_gt_of_ne hn with hlt|hgt
  · rw [mixedPairLap_ordered_lt _ _ _ hlt,orderedRow_eq _ _ _ _ hlt,
      mixedVec_short_lt _ _ _ hlt]
    ring
  · rw [mixedPairLap_ordered_gt _ _ _ hgt,orderedRow_eq _ _ _ _ hgt,
      mixedVec_short_gt _ _ _ hgt]
    ring

theorem sector_mixed_intertwine (v : Fin n → ℂ) (x y : Fin n) (hxy:x≠y)
    (p : Equiv.Perm (Fin n)) :
    sectorLap (singleCharge x (1:ZMod 2)) (fun q => mixedVec v (q x) (q y)) p =
      mixedVec (naturalMat (-1) v) (p x) (p y) := by
  rw [←mixedPair_intertwine v (p x) (p y) (fun h => hxy (p.injective h))]
  unfold sectorLap mixedPairLap
  apply sum_congr rfl
  intro k hk
  rw [chargeSum_single]
  simp only [Equiv.trans_apply,reversePerm_apply]
  split_ifs <;> simp

end
end Pancake
