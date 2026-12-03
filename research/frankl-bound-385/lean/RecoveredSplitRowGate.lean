import RecoveredRowGate
open Real
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000
namespace FranklRecovery.Features
open FranklMaxCert FranklRecovery.Scalar
theorem amp_cell_sound {X:QBox}{x:ℝ}(h0:0≤X.lo)(h1:X.hi≤1)(hx:X.Mem x)
    (j:Fin 200)(hj:cell x=j):IBox.Sound (IBox.ampBox X (cellRegime j)) (amp x):=by
  have ⟨x0,x1⟩:=IBox.x_unit h0 h1 hx
  by_cases he:x=1/2
  · rw [←hj,cell_half x0 x1 he]
    subst x
    exact amp_calibrated_half X h0 h1 hx
  · rw [←hj,cell_regime x0 x1 he]
    exact IBox.samp h0 h1 hx

theorem k_cell_sound {X:QBox}{x:ℝ}(h0:0≤X.lo)(h1:X.hi≤1)(hx:X.Mem x)
    (j:Fin 200)(hj:cell x=j):IBox.Sound (IBox.kb X (cellRegime j)) (kArc x):=by
  have ⟨x0,x1⟩:=IBox.x_unit h0 h1 hx
  by_cases he:x=1/2
  · rw [←hj,cell_half x0 x1 he]
    subst x
    exact k_calibrated_half X hx
  · rw [←hj,cell_regime x0 x1 he]
    exact IBox.skb hx x0

/-- Each costly transcendental coordinate is computed only in its own
acceptance check. This avoids evaluator duplication of the full row. -/
def runCoreCol (j:Fin 200)(X:QBox)(i:Fin 11):Option QBox:=
  match i.val with
  |0=>some (QBox.exactQ 1)
  |1=>some X
  |2=>Bounds.hr X
  |3=>IBox.phi X
  |4=>IBox.dBox X
  |5=>some (earlyBox X j)
  |6=>(Bounds.hr X).map (lateBox X)
  |7=>some (knotBox X j)
  |8=>IBox.ampBox X (cellRegime j)
  |9=>some (varBox X)
  |10=>IBox.kb X (cellRegime j)
  | _ => none

def runProbeCol (X:QBox)(i:Fin 14):Option QBox:=
  if h:i.val<12 then some (maxZeroBox (minusBox X (QBox.exactQ ((hingeAnchorRaw ⟨i.val,h⟩:ℚ)/100))))
  else if i.val=12 then IBox.nn (IBox.sub IBox.L2 (Bounds.hr X)) else some X.sqQ

def runCol (j:Fin 200)(X:QBox)(i:Fin 25):Option QBox:=
  Fin.addCases (m:=11) (n:=14) (motive:=fun _=>Option QBox) (runCoreCol j X) (runProbeCol X) i

theorem runCol_sound {X:QBox}{x:ℝ}(h0:0≤X.lo)(h1:X.hi≤1)(hx:X.Mem x)(w0:0≤W x)
    (j:Fin 200)(hj:cell x=j)(i:Fin 25):IBox.Sound (runCol j X i) (features x i):=by
  have H:IBox.Sound (Bounds.hr X) (binEntropy x):=fun Y h=>Bounds.hr_sound h0 h1 hx h
  refine Fin.addCases (m:=11) (n:=14)
    (motive:=fun i=>IBox.Sound (runCol j X i) (features x i)) (fun i=>?_) (fun i=>?_) i
  · simp only [runCol,features,Fin.addCases_left]
    fin_cases i
    · exact IBox.sv (QBox.mem_exactQ 1)
    · exact IBox.sv hx
    · exact H
    · exact IBox.sphi hx h0 h1
    · exact IBox.sdBox h0 h1 hx w0
    · exact IBox.sv (earlyBox_sound hx j hj)
    · exact IBox.s_unary H (lateBox X) (fun Y h=>lateBox_sound hx h)
    · exact IBox.sv (knotBox_sound hx j hj)
    · exact amp_cell_sound h0 h1 hx j hj
    · exact IBox.sv (varBox_sound hx)
    · exact k_cell_sound h0 h1 hx j hj
  · simp only [runCol,features,Fin.addCases_right]
    unfold probes runProbeCol
    split
    next h=>exact IBox.sv (by simpa using maxZeroBox_sound (minusBox_sound hx (QBox.mem_exactQ ((hingeAnchorRaw ⟨i.val,h⟩:ℚ)/100))))
    next h=>
      split
      next h=>exact IBox.spos (IBox.ssub IBox.sL2 H) (sub_nonneg.mpr binEntropy_le_log_two)
      next=>exact IBox.sv (QBox.mem_sqQ hx)

def colPass (X:Option QBox)(R:IntBox):Bool:=match X with
  | none=>false
  | some B=>decide ((boxToInt B).sub R)

theorem colPass_sound {X:Option QBox}{R:IntBox}{x:ℝ}(h:IBox.Sound X x)(k:colPass X R=true):
    R.mem ((featureScale:ℝ)*x):=by
  cases e:X with
  | none=>simp [colPass,e] at k
  | some B=>
    have H:(boxToInt B).sub R:=of_decide_eq_true (by simpa [colPass,e] using k)
    exact IntBox.mem_of_sub H (boxToInt_sound (h B e))

def splitRowGate (j:Fin 200)(a b:ℕ)(R:Row):Bool:=
  (List.ofFn (fun i=>colPass (runCol j (smoothBox j.val a b) i) (R i))).all id

theorem splitRowGate_sound (j:Fin 200)(a b:ℕ)(R:Row)(h:splitRowGate j a b R=true)
    {x:ℝ}(h0:0≤(smoothBox j.val a b).lo)(h1:(smoothBox j.val a b).hi≤1)
    (hx:(smoothBox j.val a b).Mem x)(hj:cell x=j)(hw:0≤W x):
    rowMem R (features x) featureScale:=by
  intro i
  unfold splitRowGate at h
  rw [List.all_eq_true] at h
  exact colPass_sound (runCol_sound h0 h1 hx hw j hj i) (h _ (List.mem_ofFn.mpr ⟨i,rfl⟩))

#print axioms splitRowGate_sound
end FranklRecovery.Features
