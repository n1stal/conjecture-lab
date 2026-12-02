module
public import WagnerWitnessGraph
@[expose] public section
namespace Wagner
open Finset

theorem maskSet_or (m n:ℕ) : maskSet (m ||| n)=maskSet m ∪ maskSet n := by
 ext i
 simp [maskSet_mem,Nat.testBit_or]

theorem maskSet_and (m n:ℕ) : maskSet (m &&& n)=maskSet m ∩ maskSet n := by
 ext i
 simp [maskSet_mem,Nat.testBit_and]

theorem maskSet_diff (m n:ℕ) : maskSet (m &&& (4095 ^^^ n))=maskSet m \ maskSet n := by
 ext i
 have h : (4095:ℕ).testBit i.val=true := by
   change (2^12-1:ℕ).testBit i.val=true
   rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true i.isLt
 simp [maskSet_mem,Nat.testBit_and,Nat.testBit_xor,h]

theorem maskSet_pow (i:Fin 12) : maskSet (2^i.val)={i} := by
 ext j
 simp [maskSet_mem,Nat.testBit_two_pow,Fin.ext_iff,eq_comm]

theorem maskSet_surj (C:Finset (Fin 12)) : ∃ m<4096,maskSet m=C := by
 induction C using Finset.induction_on with
 | empty =>
   exact ⟨0,by decide,by decide⟩
 | @insert i C hi ih =>
   obtain ⟨m,hm,he⟩ := ih
   refine ⟨m ||| 2^i.val,?_,?_⟩
   · change m ||| 2^i.val < 2^12
     apply Nat.lt_pow_two_of_testBit
     intro j hj
     have hp : 2^i.val < 2^j := by
       exact Nat.pow_lt_pow_right (by decide) (by omega)
     rw [Nat.testBit_or,Nat.testBit_lt_two_pow hp,Nat.testBit_lt_two_pow (show m<2^j from lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide : 0<2) hj))]
     rfl
   · rw [maskSet_or,maskSet_pow,he,Finset.union_comm]
     simp

theorem maskSet_inj {m n:ℕ} (hm:m<4096)(hn:n<4096) (he:maskSet m=maskSet n) : m=n := by
 apply Nat.eq_of_testBit_eq
 intro i
 by_cases hi:i<12
 · have h := congrArg (fun A:Finset (Fin 12) => (⟨i,hi⟩:Fin 12)∈A) he
   simp only [maskSet_mem] at h
   cases hm' : m.testBit i <;> cases hn' : n.testBit i <;> simp_all
 · have hj:4096≤2^i := Nat.pow_le_pow_right (by decide : 0<2) (show 12≤i by omega)
   rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm hj),Nat.testBit_lt_two_pow (lt_of_lt_of_le hn hj)]

end Wagner
