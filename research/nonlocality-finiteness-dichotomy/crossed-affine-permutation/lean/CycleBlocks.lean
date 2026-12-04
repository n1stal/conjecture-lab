module
public import FixedGray

@[expose] public section
noncomputable section
namespace FixedPermutation
open OptimalModPR
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- A consecutive ordered list of path blocks of positive lengths. -/
def blockSize {I:Type*}(d:I → ℕ)(bs:List I):ℕ := (bs.map d).sum

def blockKeep {I:Type*}(d:I → ℕ):List I → ℕ → Bool
  | [],_ => false
  | a::bs,i => if i < d a then decide (i+1 < d a) else blockKeep d bs (i-d a)

def blockMate {I:Type*}(d:I → ℕ)(bs:List I)(s:ℕ)(x:Bool)(i:ℕ):ℕ := 
  let j := mate (blockSize d bs) s x i
  if blockKeep d bs (min i j) then j else i

lemma blockMate_lt {I:Type*}{d:I → ℕ}{bs:List I}{s i:ℕ}(hi:i < blockSize d bs)(x:Bool):
    blockMate d bs s x i < blockSize d bs := by
  unfold blockMate
  dsimp only
  split_ifs
  · exact mate_lt hi x
  · exact hi

lemma blockMate_left {I:Type*}{d:I → ℕ}{bs:List I}{a:I}{s i:ℕ}(hi:i < d a)(x:Bool):
    blockMate d (a::bs) s x i=mate (d a) s x i := by
  have hsize:blockSize d (a::bs)=d a+blockSize d bs := rfl
  have hmin:min i (mate (d a+blockSize d bs) s x i) < d a := 
    lt_of_le_of_lt (min_le_left _ _) hi
  unfold blockMate
  rw [hsize]
  simp only [blockKeep,ite_eq_left hmin,decide_eq_true_eq]
  by_cases hp:(s+i)%2=color x
  · simp only [mate,ite_eq_left hp]
    by_cases hu:i+1 < d a
    · have ht:i+1 < d a+blockSize d bs := by omega
      simp [hu,ht,show min i (i+1)=i by omega]
    · have he:i+1=d a := by omega
      by_cases ht:i+1 < d a+blockSize d bs
      · simp only [hu,ht,ite_true,ite_false,min_eq_left (Nat.le_succ i)]
      · simp only [hu,ht,ite_false,min_self]
  · simp only [mate,ite_eq_right hp]
    by_cases hz:0 < i
    · have hl:i-1+1 < d a := by omega
      have hm:min i (i-1)=i-1 := by omega
      simp [hz,hl,hm]
    · simp [hz]

lemma blockMate_right {I:Type*}{d:I → ℕ}{bs:List I}{a:I}{s i:ℕ}
    (hi:d a ≤ i)(ht:i < blockSize d (a::bs))(x:Bool):
    blockMate d (a::bs) s x i=d a+blockMate d bs (s+d a) x (i-d a) := by
  have hsize:blockSize d (a::bs)=d a+blockSize d bs := rfl
  rw [hsize] at ht
  have he:(s+d a+(i-d a))%2=(s+i)%2 := by congr 1;omega
  have hzero:d a+(i-d a)=i := by omega
  unfold blockMate
  rw [hsize]
  by_cases hp:(s+i)%2=color x
  · simp only [mate,he,ite_eq_left hp]
    by_cases hu:i+1 < d a+blockSize d bs
    · have hv:i-d a+1 < blockSize d bs := by omega
      simp only [hu,hv,ite_true,min_eq_left (Nat.le_succ _),blockKeep,Nat.not_lt.mpr hi,
        ite_false]
      split_ifs <;> omega
    · have hv:¬i-d a+1 < blockSize d bs := by omega
      simp [hu,hv,hzero]
  · simp only [mate,he,ite_eq_right hp]
    by_cases hz:0 < i-d a
    · have hz':0 < i := by omega
      have hm:min i (i-1)=i-1 := by omega
      have hm':min (i-d a) (i-d a-1)=i-d a-1 := by omega
      have hia:d a ≤ i-1 := by omega
      have hsub:(i-1)-d a=i-d a-1 := by omega
      simp only [hz,hz',ite_true,hm,hm',blockKeep,Nat.not_lt.mpr hia,ite_false,hsub]
      split_ifs <;> omega
    · have hi':i=d a := by omega
      by_cases hzi:0 < i
      · have hlt:i-1 < d a := by omega
        have hnot:¬i-1+1 < d a := by omega
        have hm:min i (i-1)=i-1 := by omega
        simp [hz,hzi,hm,blockKeep,hlt,hnot,hzero]
      · simp [hz,hzi,hzero]

lemma blockMate_fixed {n:ℕ}{I:Type*}{d:I → ℕ}{bs:List I}
    (h:blockSize d bs=2^n)(x:Bool)(i:ℕ):
    blockMate d bs 0 x i=keptMate n (blockKeep d bs) x i := by
  simp [blockMate,keptMate,h]

/-- Abstract cyclic coordinate readout, then a chart to the original
output alphabet. Empty lists are outside the used range. -/
def readBlock {I C:Type*}[Nonempty C](d:I → ℕ)
    (read:I → ℕ → ℕ → C):List I → ℕ → ℕ → C
  | [],_,_ => Classical.choice inferInstance
  | a::bs,s,i => if i < d a then read a s i else readBlock d read bs (s+d a) (i-d a)

lemma readBlock_left {I C:Type*}[Nonempty C]{d:I → ℕ}{read:I → ℕ → ℕ → C}
    {a:I}{bs:List I}{s i:ℕ}(hi:i < d a):
    readBlock d read (a::bs) s i=read a s i := by simp [readBlock,hi]

lemma readBlock_right {I C:Type*}[Nonempty C]{d:I → ℕ}{read:I → ℕ → ℕ → C}
    {a:I}{bs:List I}{s i:ℕ}(hi:d a ≤ i):
    readBlock d read (a::bs) s i=readBlock d read bs (s+d a) (i-d a) := by
  simp [readBlock,Nat.not_lt.mpr hi]

theorem block_read_cycle {I C:Type*}[Nonempty C](d:I → ℕ)
    (read:I → ℕ → ℕ → C)(π:C → C)
    (hread:∀ a s i,i < d a → read a s (mate (d a) s false (mate (d a) s true i))=π (read a s i))
    (bs:List I)(s i:ℕ)(hi:i < blockSize d bs):
    readBlock d read bs s (blockMate d bs s false (blockMate d bs s true i))=
      π (readBlock d read bs s i) := by
  induction bs generalizing s i with
  | nil => simp [blockSize] at hi
  | cons a bs ih =>
    by_cases hl:i < d a
    · rw [blockMate_left hl true,blockMate_left (mate_lt hl true) false]
      rw [readBlock_left hl,readBlock_left (mate_lt (mate_lt hl true) false)]
      exact hread a s i hl
    · have hr:d a ≤ i := Nat.le_of_not_gt hl
      have htotal:blockSize d (a::bs)=d a+blockSize d bs := rfl
      have hi':i-d a < blockSize d bs := by rw [htotal] at hi;omega
      have hm := blockMate_lt (s := s+d a) hi' true
      rw [blockMate_right hr hi true]
      have hj:d a ≤ d a+blockMate d bs (s+d a) true (i-d a) := by omega
      have hj':d a+blockMate d bs (s+d a) true (i-d a) < blockSize d (a::bs) := by rw [htotal];omega
      rw [blockMate_right hj hj' false,Nat.add_sub_cancel_left]
      rw [readBlock_right hr,readBlock_right (by omega : d a ≤ d a+blockMate d bs (s+d a) false (blockMate d bs (s+d a) true (i-d a)))]
      rw [Nat.add_sub_cancel_left]
      exact ih (s+d a) (i-d a) hi'

#print axioms block_read_cycle
end FixedPermutation
