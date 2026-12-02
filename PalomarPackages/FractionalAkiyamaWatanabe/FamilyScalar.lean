module
public import FamilyModel
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
namespace FractionalForest
open Finset BigOperators

def levelWeight (b d:ℕ)(j:Fin (d+1)):ℕ := b^(d-j.val)

theorem weight_level_card (b d:ℕ)(j:Fin (d+1)):
    levelWeight b d j*b^j.val=b^d := by
  unfold levelWeight
  rw [←pow_add]
  congr 1
  omega

theorem weight_parent (b d:ℕ)(j:Fin d):
    levelWeight b d j.castSucc=b*levelWeight b d j.succ := by
  unfold levelWeight
  change b^(d-j.val)=b*b^(d-(j.val+1))
  rw [←pow_succ']
  congr 1
  omega

theorem weight_last (b d:ℕ):levelWeight b d (Fin.last d)=1 := by
  simp [levelWeight]

theorem family_scalar_bound (b d:ℕ)(hb:0<b)(hd:d≤b)
    (X O D:Fin (d+1)→ℕ)
    (hcount:∀ j,X j+O j=b^j.val+D j)
    (hD:∀ j,D j≤b^j.val)
    (hO:∀j:Fin d,(b-1)*D j.castSucc≤O j.succ):
    ∑j,levelWeight b d j*X j≤(d+3)*b^d := by
  let W:=levelWeight b d
  have hEq : (∑j,W j*X j)+(∑j,W j*O j) = (d+1)*b^d+∑j,W j*D j := by
    rw [←Finset.sum_add_distrib]
    calc
      _ = ∑ j, (b^d+W j*D j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [←Nat.mul_add,hcount,Nat.mul_add,weight_level_card]
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  have hR : ∑ j:Fin d,W j.succ*D j.castSucc ≤ b^d := by
    have hM : b*(∑ j:Fin d,W j.succ*D j.castSucc)≤d*b^d := by
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ _j:Fin d,b^d := by
          apply Finset.sum_le_sum
          intro j _
          rw [←Nat.mul_assoc,←weight_parent]
          exact Nat.mul_le_mul_left _ (hD j.castSucc) |>.trans (by rw [weight_level_card])
        _ = d*b^d := by simp
    have hM' : b*(∑ j:Fin d,W j.succ*D j.castSucc)≤b*b^d :=
      hM.trans (Nat.mul_le_mul_right _ hd)
    exact Nat.le_of_mul_le_mul_left hM' hb
  have hP : ∀j:Fin d,W j.castSucc*D j.castSucc≤W j.succ*O j.succ+W j.succ*D j.castSucc := by
    intro j
    have H:=Nat.mul_le_mul_left (W j.succ) (hO j)
    have hpw:W j.castSucc=b*W j.succ := weight_parent b d j
    rw [hpw]
    calc
      b*W j.succ*D j.castSucc = W j.succ*((b-1)*D j.castSucc)+W j.succ*D j.castSucc := by
        calc
          b*W j.succ*D j.castSucc = ((b-1)+1)*W j.succ*D j.castSucc := by
            rw [Nat.sub_add_cancel (by omega : 1≤b)]
          _ = _ := by rw [Nat.add_mul,Nat.add_mul,one_mul]; ac_rfl
      _ ≤ _ := Nat.add_le_add_right H _
  have hSumP : ∑ j:Fin d,W j.castSucc*D j.castSucc ≤
      (∑ j:Fin d,W j.succ*O j.succ)+(∑ j:Fin d,W j.succ*D j.castSucc) := by
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun j _=>hP j)
  have hlast : W (Fin.last d)*D (Fin.last d)≤b^d := by
    have hw:W (Fin.last d)=1 := weight_last b d
    rw [hw,one_mul]
    simpa using hD (Fin.last d)
  have hDsum : ∑j,W j*D j ≤ (∑j,W j*O j)+2*b^d := by
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ]
    omega
  change ∑j,W j*X j≤(d+3)*b^d
  rw [Nat.add_mul]
  rw [Nat.add_mul] at hEq
  omega

end FractionalForest
