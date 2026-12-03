import RecoveredPlaneReflection
import RecoveredEntropyRange
open Real Set
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000
namespace FranklRecovery.Features
open FranklEntropy FranklMaxCert Scalar

def minusBox (X Y:QBox):QBox:=X.plus Y.negQ
theorem minusBox_sound {X Y:QBox}{x y:ℝ}(hx:X.Mem x)(hy:Y.Mem y):
    (minusBox X Y).Mem (x-y):=by
  rw [sub_eq_add_neg]
  exact QBox.mem_plus hx (QBox.mem_negQ hy)

def maxZeroBox (X:QBox):QBox:=⟨max 0 X.lo,max 0 X.hi⟩
theorem maxZeroBox_sound {X:QBox}{x:ℝ}(hx:X.Mem x):(maxZeroBox X).Mem (max 0 x):=by
  unfold maxZeroBox QBox.Mem
  push_cast
  exact ⟨max_le_max le_rfl hx.1,max_le_max le_rfl hx.2⟩

def anchorXQ (i:Fin 39):ℚ:=(anchorXRaw i:ℚ)/200
def anchorFQ (i:Fin 39):ℚ:=(anchorFRaw i:ℚ)/10000000
def anchorKQ (i:Fin 39):ℚ:=(anchorKRaw i:ℚ)/10000000
def knotXQ (i:Fin 59):ℚ:=(knotXRaw i:ℚ)/200
def knotTQ (i:Fin 59):ℚ:=(knotTRaw i:ℚ)/10000000

theorem anchorX_cast (i:Fin 39):(anchorXQ i:ℝ)=anchorX i:=by simp [anchorXQ,anchorX]
theorem anchorF_cast (i:Fin 39):(anchorFQ i:ℝ)=anchorF i:=by simp [anchorFQ,anchorF]
theorem anchorK_cast (i:Fin 39):(anchorKQ i:ℝ)=anchorK i:=by simp [anchorKQ,anchorK]
theorem knotX_cast (i:Fin 59):(knotXQ i:ℝ)=knotX i:=by simp [knotXQ,knotX]
theorem knotT_cast (i:Fin 59):(knotTQ i:ℝ)=knotT i:=by simp [knotTQ,knotT]

def fracBox (X:QBox)(a b:ℚ):QBox:=
  (minusBox X (QBox.exactQ a)).times (QBox.exactQ ((b-a)⁻¹))
theorem fracBox_sound {X:QBox}{x:ℝ}(hx:X.Mem x)(a b:ℚ):
    (fracBox X a b).Mem ((x-a)/((b:ℝ)-a)):=by
  have H:=QBox.mem_times (minusBox_sound hx (QBox.mem_exactQ a)) (QBox.mem_exactQ ((b-a)⁻¹))
  simpa [fracBox,div_eq_mul_inv] using H

def earlyBox (X:QBox)(j:Fin 200):QBox:=
  let i:=anchorSlot j
  let y:=anchorXQ i.castSucc
  let z:=anchorXQ i.succ
  let t:=fracBox X y z
  let e0:=anchorFQ i.castSucc
  let e1:=anchorFQ i.succ
  let k:=(z-y)*(anchorKQ i.castSucc-anchorKQ i.succ)
  ((QBox.exactQ e0).plus (t.times (QBox.exactQ (e1-e0)))).plus
    ((t.times (minusBox (QBox.exactQ 1) t)).times (QBox.exactQ k))

theorem earlyBox_sound {X:QBox}{x:ℝ}(hx:X.Mem x)(j:Fin 200)(hj:cell x=j):
    (earlyBox X j).Mem (early x):=by
  let i:=anchorSlot j
  let y:=anchorXQ i.castSucc
  let z:=anchorXQ i.succ
  let t:=fracBox X y z
  let e0:=anchorFQ i.castSucc
  let e1:=anchorFQ i.succ
  let k:=(z-y)*(anchorKQ i.castSucc-anchorKQ i.succ)
  let a:ℝ:=(x-y)/((z:ℝ)-y)
  have hT:=fracBox_sound hx y z
  have H:=QBox.mem_plus
    (QBox.mem_plus (QBox.mem_exactQ e0) (QBox.mem_times hT (QBox.mem_exactQ (e1-e0))))
    (QBox.mem_times (QBox.mem_times hT (minusBox_sound (QBox.mem_exactQ 1) hT)) (QBox.mem_exactQ k))
  convert H using 1
  · rfl
  · unfold early anchorEarlyAt
    rw [hj]
    change _=(e0:ℝ)+a*((e1-e0:ℚ):ℝ)+a*(((1:ℚ):ℝ)-a)*(k:ℝ)
    unfold a k e0 e1 y z
    push_cast
    rw [anchorX_cast,anchorX_cast,anchorF_cast,anchorF_cast,anchorK_cast,anchorK_cast]
    ring

def lateBoxAt (X H:QBox)(i:Fin 39):QBox:=
  minusBox (minusBox ((QBox.exactQ (anchorXQ i-123423/200000)).times H) (QBox.exactQ (anchorFQ i)))
    ((QBox.exactQ (anchorKQ i)).times (minusBox X (QBox.exactQ (anchorXQ i))))

theorem lateBoxAt_sound {X H:QBox}{x:ℝ}(hx:X.Mem x)(hh:H.Mem (binEntropy x))(i:Fin 39):
    (lateBoxAt X H i).Mem (lateAt i x):=by
  have h:=minusBox_sound (minusBox_sound (QBox.mem_times (QBox.mem_exactQ (anchorXQ i-123423/200000)) hh)
    (QBox.mem_exactQ (anchorFQ i))) (QBox.mem_times (QBox.mem_exactQ (anchorKQ i)) (minusBox_sound hx (QBox.mem_exactQ (anchorXQ i))))
  convert h using 1
  · rfl
  · unfold lateAt m q
    push_cast
    rw [anchorX_cast,anchorK_cast,anchorF_cast]
    ring

def lateBox (X H:QBox):QBox:=⟨
  Finset.univ.inf' Finset.univ_nonempty (fun i:Fin 39=>(lateBoxAt X H i).lo),
  Finset.univ.inf' Finset.univ_nonempty (fun i:Fin 39=>(lateBoxAt X H i).hi)⟩

theorem lateBox_sound {X H:QBox}{x:ℝ}(hx:X.Mem x)(hh:H.Mem (binEntropy x)):
    (lateBox X H).Mem (late x):=by
  unfold lateBox QBox.Mem late
  constructor
  · rw [Finset.le_inf'_iff]
    intro i _
    apply le_trans _ (lateBoxAt_sound hx hh i).1
    change ((Finset.univ.inf' Finset.univ_nonempty (fun j:Fin 39=>(lateBoxAt X H j).lo):ℚ):ℝ)≤_
    exact (Rat.cast_le (K:=ℝ)).mpr (Finset.inf'_le (fun j:Fin 39=>(lateBoxAt X H j).lo) (Finset.mem_univ i))
  · obtain ⟨i,hi,hEq⟩:=Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i:Fin 39=>(lateBoxAt X H i).hi)
    change _≤((Finset.univ.inf' Finset.univ_nonempty (fun j:Fin 39=>(lateBoxAt X H j).hi):ℚ):ℝ)
    rw [hEq]
    exact (Finset.inf'_le (fun i=>lateAt i x) hi).trans (lateBoxAt_sound hx hh i).2

def knotBox (X:QBox)(j:Fin 200):QBox:=
  let i:=knotSlot j
  let t:=fracBox X (knotXQ i.castSucc) (knotXQ i.succ)
  (QBox.exactQ (knotTQ i.castSucc)).plus (t.times (QBox.exactQ (knotTQ i.succ-knotTQ i.castSucc)))

theorem knotBox_sound {X:QBox}{x:ℝ}(hx:X.Mem x)(j:Fin 200)(hj:cell x=j):
    (knotBox X j).Mem (T x):=by
  let i:=knotSlot j
  have h:=QBox.mem_plus (QBox.mem_exactQ (knotTQ i.castSucc))
    (QBox.mem_times (fracBox_sound hx (knotXQ i.castSucc) (knotXQ i.succ))
      (QBox.mem_exactQ (knotTQ i.succ-knotTQ i.castSucc)))
  convert h using 1
  · rfl
  · unfold T knotInterp
    rw [hj]
    push_cast
    rw [knotX_cast,knotX_cast,knotT_cast,knotT_cast]
    ring

def varBox (X:QBox):QBox:=X.times (minusBox (QBox.exactQ 1) X)
theorem varBox_sound {X:QBox}{x:ℝ}(hx:X.Mem x):
    (varBox X).Mem (x*(1-x)):=by
  exact QBox.mem_times hx (minusBox_sound (QBox.mem_exactQ 1) hx)

def probeBoxes (X H L:QBox)(i:Fin 14):QBox:=
  if h:i.val<12 then maxZeroBox (minusBox X (QBox.exactQ ((hingeAnchorRaw ⟨i.val,h⟩:ℚ)/100)))
  else if i.val=12 then maxZeroBox (minusBox L H) else X.sqQ

theorem probeBoxes_sound {X H L:QBox}{x:ℝ}(hx:X.Mem x)(hh:H.Mem (binEntropy x))(hl:L.Mem (log 2))(i:Fin 14):
    (probeBoxes X H L i).Mem (probes x i):=by
  unfold probeBoxes probes
  split
  · rename_i h
    simpa using maxZeroBox_sound (minusBox_sound hx (QBox.mem_exactQ ((hingeAnchorRaw ⟨i.val,h⟩:ℚ)/100)))
  · rename_i h
    split
    · rename_i k
      have hh0:0≤log 2-binEntropy x:=sub_nonneg.mpr binEntropy_le_log_two
      simpa [max_eq_right hh0] using maxZeroBox_sound (minusBox_sound hl hh)
    · rename_i k
      exact QBox.mem_sqQ hx

def featureBoxes (X H L P D B K:QBox)(j:Fin 200):Fin 25→QBox:=
  fun i=>Fin.addCases (m:=11) (n:=14) (motive:=fun _=>QBox)
    (![QBox.exactQ 1,X,H,P,D,earlyBox X j,lateBox X H,knotBox X j,B,varBox X,K]:Fin 11→QBox)
    (probeBoxes X H L) i

theorem featureBoxes_sound {X H L P D B K:QBox}{x:ℝ}(j:Fin 200)(hj:cell x=j)
    (hx:X.Mem x)(hh:H.Mem (binEntropy x))(hl:L.Mem (log 2))
    (hp:P.Mem (ph x))(hd:D.Mem (d x))(hb:B.Mem (amp x))(hk:K.Mem (kArc x)):
    ∀i,(featureBoxes X H L P D B K j i).Mem (features x i):=by
  intro i
  refine Fin.addCases (m:=11) (n:=14)
    (motive:=fun i=>(featureBoxes X H L P D B K j i).Mem (features x i)) (fun i=>?_) (fun i=>?_) i
  · simp only [featureBoxes,features,Fin.addCases_left]
    fin_cases i
    · exact QBox.mem_exactQ 1
    · exact hx
    · exact hh
    · exact hp
    · exact hd
    · exact earlyBox_sound hx j hj
    · exact lateBox_sound hx hh
    · exact knotBox_sound hx j hj
    · exact hb
    · exact varBox_sound hx
    · exact hk
  · simp only [featureBoxes,features,Fin.addCases_right]
    exact probeBoxes_sound hx hh hl i

def boxToInt (X:QBox):IntBox:=⟨⌊X.lo*(featureScale:ℚ)⌋,⌈X.hi*(featureScale:ℚ)⌉⟩
theorem boxToInt_sound {X:QBox}{x:ℝ}(hx:X.Mem x):
    (boxToInt X).mem ((featureScale:ℝ)*x):=by
  have hp:(0:ℝ)≤featureScale:=by norm_num [featureScale]
  unfold boxToInt IntBox.mem
  constructor
  · have h:=Int.floor_le (X.lo*(featureScale:ℚ))
    have h':((⌊X.lo*(featureScale:ℚ)⌋:ℤ):ℝ)≤(X.lo:ℝ)*(featureScale:ℝ):=by exact_mod_cast h
    exact h'.trans (mul_comm (X.lo:ℝ) _ ▸ mul_le_mul_of_nonneg_left hx.1 hp)
  · have h:=Int.le_ceil (X.hi*(featureScale:ℚ))
    have h':(X.hi:ℝ)*(featureScale:ℝ)≤((⌈X.hi*(featureScale:ℚ)⌉:ℤ):ℝ):=by exact_mod_cast h
    exact (mul_le_mul_of_nonneg_left hx.2 hp).trans (mul_comm (featureScale:ℝ) _ ▸ h')

#print axioms featureBoxes_sound
#print axioms boxToInt_sound
end FranklRecovery.Features
