module
public import BinaryLabel
public import NegativeCircuitSidon

/-! A sorted, nonnegative Schmidt-amplitude lift of an arbitrary nonnegative
Walsh vector, and its literal one-pair computational-basis permutation. -/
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

lemma label_cons {n}(b:Bit)(x:H n):
    label (Fin.cons b x)=2*label x+if b=0 then 0 else 1:=by
  unfold label
  rw[Fin.sum_univ_succ]
  simp only[Fin.cons_zero,Fin.cons_succ,Fin.val_zero,pow_zero,Fin.val_succ]
  have he:(∑i:Fin n,if x i=0 then (0:ℤ) else 2^(i.val+1))=
      2*(∑i:Fin n,if x i=0 then (0:ℤ) else 2^i.val):=by
    rw[Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp [pow_succ,mul_comm]
  rw[he]
  ring
lemma label_tail {n}(x:H (n+1)):
    label x=2*label (Fin.tail x)+if x 0=0 then 0 else 1:=by
  rw[←label_cons]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j=>?_) i <;> simp[Fin.tail]

def bankU {n}(v:H n→ℝ)(x:H n):ℝ:=v x+2*∑y∈Finset.univ.filter (fun y=>label x<label y),v y

def liftWith {n}(u v:H n→ℝ)(x:H (n+1)):ℝ:=u (Fin.tail x)+bitChar (x 0)*v (Fin.tail x)

def liftSorted {n}(v:H n→ℝ):H (n+1)→ℝ:=liftWith (bankU v) v

lemma liftWith_cons {n}(u v:H n→ℝ)(b:Bit)(x:H n):
    liftWith u v (Fin.cons b x)=u x+bitChar b*v x:=by simp[liftWith,Fin.tail_cons]
lemma bankU_minus {n}(v:H n→ℝ)(x:H n):bankU v x-v x=
    2*∑y∈Finset.univ.filter (fun y=>label x<label y),v y:=by unfold bankU;ring
lemma bankU_plus {n}(v:H n→ℝ)(x:H n):bankU v x+v x=
    2*(∑y∈Finset.univ.filter (fun y=>label x≤label y),v y):=by
  classical
  have he:Finset.univ.filter (fun y:H n=>label x≤label y)=
      insert x (Finset.univ.filter (fun y=>label x<label y)):=by
    ext y
    simp only[Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    constructor
    · intro h
      rcases lt_or_eq_of_le h with hl|he
      · exact Or.inr hl
      · exact Or.inl (label_injective he.symm)
    · intro h;rcases h with rfl|h <;> exact le_of_lt_or_eq (by first|exact Or.inr rfl|exact Or.inl h)
  rw[he,Finset.sum_insert (by simp),bankU]
  ring
lemma bankU_order {n}(v:H n→ℝ)(hv:∀x,0≤v x){x y:H n}(h:label x<label y):
    bankU v y+v y≤bankU v x-v x:=by
  rw[bankU_plus,bankU_minus]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.trans_le (Finset.mem_filter.mp hz).2⟩
  · intro z _ _;exact hv z
lemma lift_bounds {n}(u v:H n→ℝ)(hv:∀x,0≤v x)(x:H (n+1)):
    u (Fin.tail x)-v (Fin.tail x)≤liftWith u v x ∧
    liftWith u v x≤u (Fin.tail x)+v (Fin.tail x):=by
  rcases bit_cases (x 0) with h|h <;> simp[liftWith,h] <;> linarith[hv (Fin.tail x)]

theorem liftSorted_nonneg {n}(v:H n→ℝ)(hv:∀x,0≤v x)(x:H (n+1)):0≤liftSorted v x:=by
  have h:(0:ℝ)≤bankU v (Fin.tail x)-v (Fin.tail x):=by
    rw[bankU_minus];exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun y _=>hv y))
  exact h.trans (lift_bounds (bankU v) v hv x).1

theorem liftSorted_sorted {n}(v:H n→ℝ)(hv:∀x,0≤v x):sortedCB (liftSorted v):=by
  intro x y hxy
  have hxl:=label_tail x
  have hyl:=label_tail y
  have htail:label (Fin.tail x)≤label (Fin.tail y):=by
    by_contra h
    rcases bit_cases (x 0) with hx|hx <;> rcases bit_cases (y 0) with hy|hy <;>
      simp[hx,hy] at hxl hyl <;> omega
  rcases lt_or_eq_of_le htail with hl|he
  · exact (lift_bounds (bankU v) v hv y).2.trans ((bankU_order v hv hl).trans
      (lift_bounds (bankU v) v hv x).1)
  · have ht:Fin.tail x=Fin.tail y:=label_injective he
    rcases bit_cases (x 0) with hx|hx <;> rcases bit_cases (y 0) with hy|hy <;>
      simp[liftSorted,liftWith,ht,hx,hy]
    · exact hv (Fin.tail y)
    · simp[hx,hy,he] at hxl hyl
      omega

/-- A genuine permutation flipping the low bit in exactly one chosen
high-label pair, leaving all other labels unchanged. -/
def flipPair {n}(p:H n)(x:H (n+1)):H (n+1):=
  if Fin.tail x=p then Fin.cons (x 0+1) (Fin.tail x) else x
lemma flipPair_tail {n}(p:H n)(x:H (n+1)):Fin.tail (flipPair p x)=Fin.tail x:=by
  by_cases h:Fin.tail x=p <;> simp[flipPair,h,Fin.tail_cons]
lemma flipPair_invol {n}(p:H n):Function.Involutive (flipPair p):=by
  intro x
  unfold flipPair
  by_cases h:Fin.tail x=p
  · rw[ite_eq_left h]
    simp only[Fin.tail_cons,Fin.cons_zero,h,ite_true,add_assoc,bit_self,add_zero]
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp
    · simpa [Fin.tail] using (congrFun h j).symm
  · rw[ite_eq_right h,ite_eq_right h]

def flipPairPerm {n}(p:H n):Equiv.Perm (H (n+1)):=(flipPair_invol p).toPerm _

lemma liftCircuit_permute {n}(A:ℝ)(hn:2≤n)(p:Fin n):
    liftWith (bankU (circuitV (n:=n) A)) (circuitFlip A p)=
      liftSorted (circuitV A)∘flipPairPerm (axis p):=by
  funext x
  have hs:=circuitFlip_eq_sign A hn p (Fin.tail x)
  by_cases h:Fin.tail x=axis p
  · rw[h] at hs
    have hs':bitChar (x 0+1)=-bitChar (x 0):=by simp[bitChar_add]
    simp[liftWith,liftSorted,flipPairPerm,flipPair,h,Fin.tail_cons,hs,flipSign,hs']
  · simp[liftWith,liftSorted,flipPairPerm,flipPair,h,hs,flipSign]

def perturbed {n}(g:H n→ℝ)(t:ℝ)(x:H n):ℝ:=1+t*g x
lemma perturbed_permute {n}(g:H n→ℝ)(t:ℝ)(p:Equiv.Perm (H n)):
    perturbed (g∘p) t=perturbed g t∘p:=rfl
lemma perturbed_pos {n}(g:H n→ℝ)(hg:∀x,0≤g x)(t:ℝ)(ht:0≤t)(x:H n):0<perturbed g t x:=by
  unfold perturbed;linarith[mul_nonneg ht (hg x)]
lemma perturbed_sorted {n}(g:H n→ℝ)(hg:sortedCB g)(t:ℝ)(ht:0≤t):sortedCB (perturbed g t):=by
  intro x y hxy
  unfold perturbed
  linarith[mul_le_mul_of_nonneg_left (hg x y hxy) ht]

#print axioms liftSorted_sorted
#print axioms liftCircuit_permute
end E27
end
