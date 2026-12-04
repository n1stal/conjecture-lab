module
public import WalshFinite
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.Powerset

/-! Walsh transform of a genuine binary linear circuit and its one-sign flip. -/
@[expose] public section
noncomputable section
namespace E27
open scoped BigOperators Classical
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def axis {n:ℕ}(i:Fin n):H n:=fun j=>if j=i then 1 else 0
def ones (n:ℕ):H n:=fun _=>1
@[simp] lemma axis_at {n}(i:Fin n):axis i i=1:=by simp [axis]
lemma axis_off {n}{i j:Fin n}(h:j≠i):axis i j=0:=by simp [axis,h]
lemma axis_ne_zero {n}(i:Fin n):axis i≠0:=by
  intro h; have he:=congrFun h i; simpa using he
lemma axis_injective {n}:Function.Injective (axis (n:=n)):=by
  intro i j h
  by_contra hn
  have he:=congrFun h i
  simp [axis,hn] at he
lemma ones_ne_zero {n}(i:Fin n):ones n≠0:=by
  intro h; have he:=congrFun h i; simp [ones] at he
lemma ones_ne_axis {n}(hn:2≤n)(i:Fin n):ones n≠axis i:=by
  have hi: ∃j:Fin n,j≠i:=by
    have hcard : 1 < Fintype.card (Fin n) := by simpa using (show 1<n by omega)
    have hsub:({i}:Finset (Fin n))⊂Finset.univ:=by
      apply lt_of_le_of_ne (Finset.subset_univ _)
      intro h; have he:=congrArg Finset.card h; simp at he; omega
    obtain ⟨j,hj,hnot⟩:=Finset.exists_of_ssubset hsub
    exact ⟨j,by simpa using hnot⟩
  obtain ⟨j,hj⟩:=hi
  intro h;have he:=congrFun h j;simp [ones,axis,hj] at he
lemma dot_axis {n}(h:H n)(i:Fin n):dot h (axis i)=h i:=by
  classical
  simp [dot,axis,Finset.sum_ite_eq',Finset.sum_ite_eq]
lemma dot_axis_left {n}(h:H n)(i:Fin n):dot (axis i) h=h i:=by
  classical
  simp [dot,axis,Finset.sum_ite_eq',Finset.sum_ite_eq]
lemma char_axis {n}(h:H n)(i:Fin n):char h (axis i)=bitChar (h i):=by simp [char,dot_axis]
lemma char_ones {n}(h:H n):char h (ones n)=∏i,bitChar (h i):=by
  unfold char dot ones
  simp only[mul_one]
  exact bitChar_sum Finset.univ h

def vectorWalsh {n}(v:H n→ℝ)(h:H n):ℝ:=∑x:H n,v x*char h x

def deltaVec {n}(x:H n)(y:H n):ℝ:=if y=x then 1 else 0

def circuitV {n}(A:ℝ)(x:H n):ℝ:=
  A*deltaVec 0 x+(∑i:Fin n,deltaVec (axis i) x)+deltaVec (ones n) x

def circuitFlip {n}(A:ℝ)(pivot:Fin n)(x:H n):ℝ:=
  circuitV A x-2*deltaVec (axis pivot) x

lemma circuitV_nonneg {n}(A:ℝ)(hA:0≤A)(x:H n):0≤circuitV A x:=by
  have hd (y:H n):0≤deltaVec y x:=by unfold deltaVec;split <;> norm_num
  unfold circuitV
  exact add_nonneg (add_nonneg (mul_nonneg hA (hd _)) (Finset.sum_nonneg (fun i _=>hd _))) (hd _)
lemma circuitV_axis {n}(A:ℝ)(hn:2≤n)(i:Fin n):circuitV A (axis i)=1:=by
  classical
  have hz:axis i≠0:=axis_ne_zero i
  have ho:axis i≠ones n:=Ne.symm (ones_ne_axis hn i)
  unfold circuitV deltaVec
  rw [ite_eq_right hz,ite_eq_right ho]
  simp only [mul_zero,zero_add,add_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    exact ite_eq_right (fun h=>hj (axis_injective h).symm)
  · simp
lemma circuitFlip_sign {n}(A:ℝ)(hn:2≤n)(pivot:Fin n)(x:H n):
    circuitFlip A pivot x=(if x=axis pivot then -1 else 1)*circuitV A x:=by
  by_cases h:x=axis pivot
  · subst x; norm_num [circuitFlip,deltaVec,circuitV_axis A hn pivot]
  · simp [circuitFlip,deltaVec,h]
lemma circuitFlip_abs {n}(A:ℝ)(hA:0≤A)(hn:2≤n)(p:Fin n)(x:H n):
    |circuitFlip A p x|=circuitV A x:=by
  rw[circuitFlip_sign A hn p x,abs_mul,abs_of_nonneg (circuitV_nonneg A hA x)]
  split <;> simp

lemma walsh_delta {n}(x h:H n):vectorWalsh (deltaVec x) h=char h x:=by
  classical
  simp [vectorWalsh,deltaVec,ite_mul,Finset.sum_ite_eq']
lemma walsh_circuit {n}(A:ℝ)(h:H n):
    vectorWalsh (circuitV A) h=A+(∑i:Fin n,bitChar (h i))+(∏i:Fin n,bitChar (h i)):=by
  classical
  unfold vectorWalsh circuitV
  simp only[add_mul,Finset.sum_add_distrib,Finset.sum_mul,mul_assoc]
  rw[←Finset.mul_sum]
  rw[Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]
  simp [deltaVec,ite_mul,Finset.sum_ite_eq',char_zero_right,char_axis,char_ones]
lemma walsh_circuit_flip {n}(A:ℝ)(p:Fin n)(h:H n):
    vectorWalsh (circuitFlip A p) h=vectorWalsh (circuitV A) h-2*bitChar (h p):=by
  unfold vectorWalsh circuitFlip
  simp only[sub_mul,Finset.sum_sub_distrib,mul_assoc,←Finset.mul_sum]
  congr 2
  simpa only [vectorWalsh,char_axis] using walsh_delta (axis p) h

def signSum {n}(h:H n):ℝ:=∑i,bitChar (h i)
def signProd {n}(h:H n):ℝ:=∏i,bitChar (h i)
lemma signSum_flip {n}(p:Fin n)(h:H n):
    signSum (h+axis p)=signSum h-2*bitChar (h p):=by
  classical
  unfold signSum
  have he:(∑i:Fin n,bitChar ((h+axis p) i))=
      (∑i∈Finset.univ.erase p,bitChar (h i))-bitChar (h p):=by
    rw[←Finset.sum_erase_add _ _ (Finset.mem_univ p)]
    have hs:(∑i∈Finset.univ.erase p,bitChar ((h+axis p) i))=
        ∑i∈Finset.univ.erase p,bitChar (h i):=by
      apply Finset.sum_congr rfl
      intro i hi
      simp [Pi.add_apply,axis_off (Finset.mem_erase.mp hi).1]
    rw[hs]
    simp [Pi.add_apply,axis_at,bitChar_add]
    ring
  rw[he,Finset.sum_erase_eq_sub (Finset.mem_univ p)]
  ring
lemma signProd_flip {n}(p:Fin n)(h:H n):signProd (h+axis p)=-signProd h:=by
  have he:signProd h=char h (ones n):=(char_ones h).symm
  rw[show signProd (h+axis p)=char (h+axis p) (ones n) from (char_ones _).symm,
    char_add_left,he]
  have hc:char (axis p) (ones n)=-1:=by
    unfold char dot ones
    simp [axis,Finset.sum_ite_eq',Finset.sum_ite_eq]
  rw[hc,mul_neg_one]
lemma signProd_cases {n}(h:H n):signProd h=1∨signProd h=-1:=by
  rw[show signProd h=char h (ones n) from (char_ones h).symm]
  rcases bit_cases (dot h (ones n)) with h0|h1
  · simp [char,h0]
  · simp [char,h1]

/-- Centered finite differences with step one on either side. -/
def diff (F:ℝ→ℝ)(A:ℝ):ℝ:=F (A+1)-F (A-1)
def diffN : ℕ → (ℝ→ℝ) → ℝ → ℝ
  | 0,F,A=>F A
  | k+1,F,A=>diffN k F (A+1)-diffN k F (A-1)
lemma diffN_comm (k:ℕ)(F:ℝ→ℝ)(A:ℝ):diffN k (diff F) A=diffN (k+1) F A:=by
  induction k generalizing A with
  | zero=>rfl
  | succ k ih=>simp [diffN,ih]

def bitsConsEquiv (n:ℕ):Bit×H n≃H (n+1) where
  toFun p:=Fin.cons p.1 p.2
  invFun h:=(h 0,Fin.tail h)
  left_inv p:=by simp [Fin.tail_cons]
  right_inv h:=by funext i; refine Fin.cases ?_ (fun j=>?_) i <;> simp [Fin.tail]
lemma bit_univ:(Finset.univ:Finset Bit)={0,1}:=by
  ext b;rcases bit_cases b with rfl|rfl <;> simp

/-- Exact repeated difference: the independent signs multiply to the
alternating parity weights. -/
theorem signs_diff (n:ℕ)(F:ℝ→ℝ)(A:ℝ):
    ∑h:H n,signProd h*F (A+signSum h)=diffN n F A:=by
  classical
  induction n generalizing A with
  | zero=>simp [signProd,signSum,diffN,Fintype.sum_unique]
  | succ n ih=>
    rw[←Equiv.sum_comp (bitsConsEquiv n),Fintype.sum_prod_type,bit_univ]
    simp only[bitsConsEquiv,Equiv.coe_fn_mk,signProd,signSum,Fin.prod_univ_succ,Fin.sum_univ_succ,
      Fin.cons_zero,Fin.cons_succ,Finset.sum_insert (by decide: (0:Bit)∉({1}:Finset Bit)),
      Finset.sum_singleton,bitChar_zero,bitChar_one,one_mul,zero_add,neg_one_mul]
    have h1:(∑h:H n,(∏i,bitChar (h i))*F (A+(1+∑i,bitChar (h i))))=diffN n F (A+1):=by
      simpa [signProd,signSum,add_assoc] using ih (A+1)
    have h2:(∑h:H n,-(∏i,bitChar (h i))*F (A+(-1+∑i,bitChar (h i))))= -diffN n F (A-1):=by
      rw [←ih (A-1),←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro h _
      have he:A+(-1+∑i:Fin n,bitChar (h i))=(A-1)+signSum h:=by unfold signSum;ring
      rw [he]
      unfold signProd
      ring
    rw[h1,h2,diffN]
    ring

/-- The exact circuit parity identity, for an arbitrary real test function. -/
theorem circuit_difference {n}(A:ℝ)(p:Fin n)(F:ℝ→ℝ):
    (∑h:H n,F (vectorWalsh (circuitV A) h))-
      (∑h:H n,F (vectorWalsh (circuitFlip A p) h))=diffN (n+1) F A:=by
  classical
  have hw (h:H n):vectorWalsh (circuitV A) h=A+signSum h+signProd h:=walsh_circuit A h
  have hf (h:H n):vectorWalsh (circuitFlip A p) (h+axis p)=A+signSum h-signProd h:=by
    rw[walsh_circuit_flip,hw,signSum_flip,signProd_flip]
    have hb:bitChar ((h+axis p) p)=-bitChar (h p):=by simp[Pi.add_apply,axis_at,bitChar_add]
    rw[hb];ring
  rw[←Equiv.sum_comp (Equiv.addRight (axis p)) (fun h=>F (vectorWalsh (circuitFlip A p) h))]
  rw [←Finset.sum_sub_distrib]
  calc
    _ = ∑h:H n,signProd h*diff F (A+signSum h):=by
      apply Finset.sum_congr rfl
      intro h _
      change F (vectorWalsh (circuitV A) h)-F (vectorWalsh (circuitFlip A p) (h+axis p))=_
      rw[hw,hf]
      rcases signProd_cases h with he|he <;> simp [he,diff,sub_eq_add_neg]
    _ = diffN n (diff F) A:=signs_diff n (diff F) A
    _ = diffN (n+1) F A:=diffN_comm n F A

#print axioms circuitFlip_abs
#print axioms circuit_difference
end E27
end
