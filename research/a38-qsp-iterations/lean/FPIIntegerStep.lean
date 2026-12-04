module
public import FPIEndpointNumbers

@[expose] public section
open scoped Matrix
namespace A38FPI
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1000
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section

def errTrig : ℝ := (10^13:ℝ)/(Q:ℝ)
theorem errTrig_nonneg : 0≤errTrig:=div_nonneg (by norm_num) Qr_pos.le
theorem errTrig_le_one : errTrig≤1:=by
  unfold errTrig
  rw [div_le_one Qr_pos]
  linarith [Qr_big]

/-- Uniform numerical factor error for the finite polynomial/trigonometric step.
The magnitude budget 3 also covers the factors 1+cos. -/
def GoodFactor (a b:ℝ) : Prop :=
  |a|≤3 ∧ |b|≤3 ∧ |a-b|≤errTrig

theorem bounded_factor {a b:ℝ} (h:|a-b|≤errTrig) (hb:|b|≤2) : GoodFactor a b := by
  exact ⟨(abs_of_error h hb).trans (by linarith [errTrig_le_one]),by linarith,h⟩
theorem sin_factor (p:ℤ) (hp:|val p|≤8) :
    GoodFactor (val (trigApprox p).sn) (Real.sin (val p)) :=
  bounded_factor (trig_approx_error p hp).1 ((Real.abs_sin_le_one _).trans (by norm_num))
theorem cos_factor (p:ℤ) (hp:|val p|≤8) :
    GoodFactor (val (trigApprox p).cs) (Real.cos (val p)) :=
  bounded_factor (trig_approx_error p hp).2 ((Real.abs_cos_le_one _).trans (by norm_num))
theorem onecos_factor (p:ℤ) (hp:|val p|≤8) :
    GoodFactor (1+val (trigApprox p).cs) (1+Real.cos (val p)) := by
  apply bounded_factor
  · rw [show 1+val (trigApprox p).cs-(1+Real.cos (val p))=
      val (trigApprox p).cs-Real.cos (val p) by ring]
    exact (trig_approx_error p hp).2
  · exact abs_one_cos _

theorem product2_err {a a' b b':ℝ} (ha:GoodFactor a a') (hb:GoodFactor b b') :
    |a*b-a'*b'|≤6*errTrig := by
  have h:=mul_diff_bound _ _ _ _ 3 3 errTrig errTrig ha.2.1 hb.1 ha.2.2 hb.2.2
  linarith
theorem product3_err {a a' b b' c c':ℝ} (ha:GoodFactor a a')
    (hb:GoodFactor b b') (hc:GoodFactor c c') :
    |a*b*c-a'*b'*c'|≤27*errTrig := by
  have hmag:|a'*b'|≤9:=by
    rw [abs_mul]
    calc
      _ ≤ (3:ℝ)*3:=mul_le_mul ha.2.1 hb.2.1 (abs_nonneg _) (by norm_num)
      _ = _:=by norm_num
  have h:=mul_diff_bound (a*b) (a'*b') c c' 9 3 (6*errTrig) errTrig
    hmag hc.1 (product2_err ha hb) hc.2.2
  linarith
theorem product4_err {a a' b b' c c' d d':ℝ} (ha:GoodFactor a a')
    (hb:GoodFactor b b') (hc:GoodFactor c c') (hd:GoodFactor d d') :
    |a*b*c*d-a'*b'*c'*d'|≤108*errTrig := by
  have hmag:|a'*b'*c'|≤27:=by
    simp only [abs_mul]
    calc
      _ ≤ (3:ℝ)*3*3:=mul_le_mul (mul_le_mul ha.2.1 hb.2.1 (abs_nonneg _) (by norm_num)) hc.2.1 (abs_nonneg _) (by norm_num)
      _ = _:=by norm_num
  have h:=mul_diff_bound (a*b*c) (a'*b'*c') d d' 27 3 (27*errTrig) errTrig
    hmag hd.1 (product3_err ha hb hc) hd.2.2
  linarith

structure IState where
  E:ℤ
  u:ℤ
  w:ℤ
  deriving DecidableEq

def izero : IState:=⟨0,0,0⟩
def valState (x:IState) : S3 := state3 (val x.E) (val x.u) (val x.w)
@[simp] theorem valState_0 (x:IState) : valState x 0=val x.E:=rfl
@[simp] theorem valState_1 (x:IState) : valState x 1=val x.u:=rfl
@[simp] theorem valState_2 (x:IState) : valState x 2=val x.w:=rfl

def iF3 (U W T:TrigInt) : ℤ :=
  U.sn*(Q+U.cs)*T.cs*(Q+W.cs)/(4*Q^3)
def iF2 (U W T:TrigInt) : ℤ :=
  (U.sn*U.sn*(Q+W.cs)*T.sn+Q*(Q+U.cs)*W.sn*T.cs)/(2*Q^3)

def intStep (x:IState) : IState :=
  let E:=trigApprox x.E
  let U:=trigApprox x.u
  let W:=trigApprox x.w
  let T:=trigApprox (x.E-x.w)
  ⟨x.E+roundedA-E.sn,x.u+roundedB-iF3 U W T,x.w+roundedD-iF2 U W T⟩

theorem iF3_round (U W T:TrigInt) :
    |val (iF3 U W T)-val U.sn*(1+val U.cs)*val T.cs*(1+val W.cs)/4|≤1/(Q:ℝ) := by
  have hn:0<(4:ℤ)*Q^3:=mul_pos (by norm_num) (pow_pos Q_pos _)
  have h:=val_ediv_error (U.sn*(Q+U.cs)*T.cs*(Q+W.cs)) (4*Q^3) hn
  have he:((U.sn*(Q+U.cs)*T.cs*(Q+W.cs):ℤ):ℝ)/((4*Q^3:ℤ):ℝ)/(Q:ℝ)=
      val U.sn*(1+val U.cs)*val T.cs*(1+val W.cs)/4:=by
    unfold val;push_cast
    field_simp [Qr_pos.ne'] <;> ring
  rw [he] at h
  exact h

theorem iF2_round (U W T:TrigInt) :
    |val (iF2 U W T)-
      (val U.sn*val U.sn*(1+val W.cs)*val T.sn+
        (1+val U.cs)*val W.sn*val T.cs)/2|≤1/(Q:ℝ) := by
  have hn:0<(2:ℤ)*Q^3:=mul_pos (by norm_num) (pow_pos Q_pos _)
  have h:=val_ediv_error (U.sn*U.sn*(Q+W.cs)*T.sn+Q*(Q+U.cs)*W.sn*T.cs) (2*Q^3) hn
  have he:((U.sn*U.sn*(Q+W.cs)*T.sn+Q*(Q+U.cs)*W.sn*T.cs:ℤ):ℝ)/
      ((2*Q^3:ℤ):ℝ)/(Q:ℝ)=
      (val U.sn*val U.sn*(1+val W.cs)*val T.sn+
        (1+val U.cs)*val W.sn*val T.cs)/2:=by
    unfold val;push_cast
    field_simp [Qr_pos.ne'] <;> ring
  rw [he] at h
  exact h

theorem F3_error (x:IState) (hu:|val x.u|≤8) (hw:|val x.w|≤8)
    (ht:|val (x.E-x.w)|≤8) :
    |val (iF3 (trigApprox x.u) (trigApprox x.w) (trigApprox (x.E-x.w)))-
      g3 (val x.E) (val x.u) (val x.w)|≤27*errTrig+1/(Q:ℝ) := by
  let U:=trigApprox x.u
  let W:=trigApprox x.w
  let T:=trigApprox (x.E-x.w)
  have h:=product4_err (sin_factor x.u hu) (onecos_factor x.u hu)
    (cos_factor (x.E-x.w) ht) (onecos_factor x.w hw)
  rw [val_sub] at h
  have h':|val U.sn*(1+val U.cs)*val T.cs*(1+val W.cs)/4-
      g3 (val x.E) (val x.u) (val x.w)|≤27*errTrig:=by
    unfold g3
    rw [←sub_div,abs_div,abs_of_pos (by norm_num:0<(4:ℝ)),
      div_le_iff₀ (by norm_num:0<(4:ℝ))]
    change |val U.sn*(1+val U.cs)*val T.cs*(1+val W.cs)-
       Real.sin (val x.u)*(1+Real.cos (val x.u))*Real.cos (val x.E-val x.w)*
       (1+Real.cos (val x.w))|≤_
    linarith
  exact (abs_sub_le _ (val U.sn*(1+val U.cs)*val T.cs*(1+val W.cs)/4) _).trans (by linarith [iF3_round U W T,h'])

theorem F2_error (x:IState) (hu:|val x.u|≤8) (hw:|val x.w|≤8)
    (ht:|val (x.E-x.w)|≤8) :
    |val (iF2 (trigApprox x.u) (trigApprox x.w) (trigApprox (x.E-x.w)))-
      g2 (val x.E) (val x.u) (val x.w)|≤68*errTrig+1/(Q:ℝ) := by
  let U:=trigApprox x.u
  let W:=trigApprox x.w
  let T:=trigApprox (x.E-x.w)
  have h1:=product4_err (sin_factor x.u hu) (sin_factor x.u hu)
    (onecos_factor x.w hw) (sin_factor (x.E-x.w) ht)
  have h2:=product3_err (onecos_factor x.u hu) (sin_factor x.w hw)
    (cos_factor (x.E-x.w) ht)
  rw [val_sub] at h1 h2
  let P:=val U.sn*val U.sn*(1+val W.cs)*val T.sn
  let P':=Real.sin (val x.u)*Real.sin (val x.u)*(1+Real.cos (val x.w))*
    Real.sin (val x.E-val x.w)
  let R:=(1+val U.cs)*val W.sn*val T.cs
  let R':=(1+Real.cos (val x.u))*Real.sin (val x.w)*Real.cos (val x.E-val x.w)
  have hP:|P-P'|≤108*errTrig:=h1
  have hR:|R-R'|≤27*errTrig:=h2
  have h':|(P+R)/2-g2 (val x.E) (val x.u) (val x.w)|≤68*errTrig:=by
    have hg:g2 (val x.E) (val x.u) (val x.w)=(P'+R')/2:=by
      unfold g2 P' R';rw [pow_two]
    rw [hg,←sub_div,abs_div,abs_of_pos (by norm_num:0<(2:ℝ)),div_le_iff₀ (by norm_num:0<(2:ℝ)),
      show P+R-(P'+R')=(P-P')+(R-R') by ring]
    exact (abs_add_le _ _).trans (by linarith [errTrig_nonneg])
  exact (abs_sub_le _ ((P+R)/2) _).trans (by
    have hround:|val (iF2 U W T)-(P+R)/2|≤1/(Q:ℝ):=iF2_round U W T
    linarith)

theorem localBudget : 100*errTrig+2/(Q:ℝ)≤(10^20:ℝ)/(Q:ℝ) := by
  unfold errTrig
  rw [show 100*((10^13:ℝ)/(Q:ℝ))+2/(Q:ℝ)=(100*10^13+2)/(Q:ℝ) by ring]
  apply div_le_div_of_nonneg_right _ Qr_pos.le
  norm_num

private theorem local_add_budget (c:ℝ) (hc:c≤100) :
    1/(Q:ℝ)+(c*errTrig+1/(Q:ℝ))≤100*errTrig+2/(Q:ℝ):=by
  calc
    _ ≤ 1/(Q:ℝ)+(100*errTrig+1/(Q:ℝ)):=add_le_add le_rfl
      (add_le_add (mul_le_mul_of_nonneg_right hc errTrig_nonneg) le_rfl)
    _ = _:=by ring

theorem intStep_error (x:IState) (hE:|val x.E|≤8) (hu:|val x.u|≤8)
    (hw:|val x.w|≤8) (ht:|val (x.E-x.w)|≤8) :
    ‖valState (intStep x)-step alphaStar (valState x)‖≤(10^20:ℝ)/(Q:ℝ) := by
  let E:=trigApprox x.E
  let U:=trigApprox x.u
  let W:=trigApprox x.w
  let T:=trigApprox (x.E-x.w)
  have hsin:= (trig_approx_error x.E hE).1
  have h3:=F3_error x hu hw ht
  have h2:=F2_error x hu hw ht
  apply (pi_norm_le_iff_of_nonneg (div_nonneg (by norm_num:0≤(10^20:ℝ)) Qr_pos.le)).mpr
  intro i
  fin_cases i
  · change |val (x.E+roundedA-E.sn)-(val x.E+A alphaStar-Real.sin (val x.E))|≤_
    rw [val_sub,val_add,show val x.E+val roundedA-val E.sn-
      (val x.E+A alphaStar-Real.sin (val x.E))=
        (val roundedA-A alphaStar)-(val E.sn-Real.sin (val x.E)) by ring]
    exact (abs_sub_add _ _).trans ((show |val roundedA-A alphaStar| +
      |val E.sn-Real.sin (val x.E)|≤100*errTrig+2/(Q:ℝ) by
        have h:=roundedA_error
        change |val E.sn-Real.sin (val x.E)|≤errTrig at hsin
        have hs:|val E.sn-Real.sin (val x.E)|≤1*errTrig+1/(Q:ℝ):=by
          rw [one_mul]
          exact hsin.trans (le_add_of_nonneg_right (div_nonneg (by norm_num) Qr_pos.le))
        exact (add_le_add h hs).trans (local_add_budget 1 (by norm_num))).trans localBudget)
  · change |val (x.u+roundedB-iF3 U W T)-
      (val x.u+b alphaStar-g3 (val x.E) (val x.u) (val x.w))|≤_
    rw [val_sub,val_add,show val x.u+val roundedB-val (iF3 U W T)-
      (val x.u+b alphaStar-g3 (val x.E) (val x.u) (val x.w))=
      (val roundedB-b alphaStar)-
        (val (iF3 U W T)-g3 (val x.E) (val x.u) (val x.w)) by ring]
    exact (abs_sub_add _ _).trans ((show |val roundedB-b alphaStar| +
       |val (iF3 U W T)-g3 (val x.E) (val x.u) (val x.w)|≤
       100*errTrig+2/(Q:ℝ) by
        have h:=roundedB_error
        change |val (iF3 U W T)-g3 (val x.E) (val x.u) (val x.w)|≤27*errTrig+1/(Q:ℝ) at h3
        exact (add_le_add h h3).trans (local_add_budget 27 (by norm_num))).trans localBudget)
  · change |val (x.w+roundedD-iF2 U W T)-
      (val x.w+d alphaStar-g2 (val x.E) (val x.u) (val x.w))|≤_
    rw [val_sub,val_add,show val x.w+val roundedD-val (iF2 U W T)-
      (val x.w+d alphaStar-g2 (val x.E) (val x.u) (val x.w))=
      (val roundedD-d alphaStar)-
        (val (iF2 U W T)-g2 (val x.E) (val x.u) (val x.w)) by ring]
    exact (abs_sub_add _ _).trans ((show |val roundedD-d alphaStar| +
       |val (iF2 U W T)-g2 (val x.E) (val x.u) (val x.w)|≤
       100*errTrig+2/(Q:ℝ) by
        have h:=roundedD_error
        change |val (iF2 U W T)-g2 (val x.E) (val x.u) (val x.w)|≤68*errTrig+1/(Q:ℝ) at h2
        exact (add_le_add h h2).trans (local_add_budget 68 (by norm_num))).trans localBudget)

#print axioms intStep_error
end
end A38FPI
