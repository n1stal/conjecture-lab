module
public import ESSUniversalHighQuotaPoint

@[expose] public section
namespace ESS1967
open Finset BenkoskiErdos1974
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 600000

/-- A finite recurrence gives the full tail bound by telescoping; there
is no limit law or infinite geometric summation premise. -/
theorem universal_point_tail_le {P:Finset ℕ}{k:ℕ}{h:ℝ}
    (hc : 0 ≤ h) (hrec : ∀ i : ℕ, k ≤ i →
      ((i+1:ℕ):ℝ) * pointMass P (i+1) ≤ h * pointMass P i)
    (hk:h<((k+1:ℕ):ℝ)):
    eventProb P reciprocalBernoulli (fun S=>k≤S.card)≤
      (((k+1:ℕ):ℝ)/(((k+1:ℕ):ℝ)-h))*pointMass P k := by
  let c:ℝ:=((k+1:ℕ):ℝ)
  let a:=h/c
  have hc0:0<c:=by dsimp[c];positivity
  have ha0:0≤a:=by dsimp[a];positivity
  have ha1:a<1:=(div_lt_one hc0).mpr hk
  have hcoef:∀j:ℕ,pointMass P (k+j+1)≤a*pointMass P (k+j):=by
    intro j
    have hrc:=hrec (k+j) (by omega)
    have hle:c≤(((k+j)+1:ℕ):ℝ):=by
      dsimp[c]
      exact_mod_cast (show k+1≤k+j+1 by omega)
    have hm:=mul_le_mul_of_nonneg_right hle (pointMass_nonneg P (k+j+1))
    apply le_of_mul_le_mul_right _ hc0
    -- The same inequality with denominator c can be rearranged exactly.
    change pointMass P (k+j+1)*c≤(a*pointMass P (k+j))*c
    have he:(a*pointMass P (k+j))*c=h*pointMass P (k+j):=by
      dsimp[a];field_simp [hc0.ne']
    rw [he,mul_comm (pointMass P (k+j+1)) c]
    exact hm.trans hrc
  have ht(j:ℕ):
      (1-a)*(∑i∈range j,pointMass P (k+i))+pointMass P (k+j)≤pointMass P k:=by
    induction j with
    | zero=>simp
    | succ j ih=>
      rw [Finset.sum_range_succ]
      have hstep:=hcoef j
      rw [←Nat.add_assoc]
      nlinarith only [ih,hstep]
  let N:=P.card+1
  let K:Finset ℕ:=(range N).image (fun j=>k+j)
  have hsum:(∑i∈range N,pointMass P (k+i))=
      eventProb P reciprocalBernoulli (fun S=>k≤S.card):=by
    have hki:Function.Injective (fun j:ℕ=>k+j):=fun x y he=>Nat.add_left_cancel he
    rw [←Finset.sum_image hki.injOn,pointMass_sum]
    unfold eventProb
    apply sampleAvg_congr
    intro S hS
    apply congrArg eventIndicator
    apply propext
    constructor
    · intro h
      obtain ⟨j,hj,he⟩:=Finset.mem_image.mp h
      omega
    · intro h
      have hcard:S.card≤P.card:=Finset.card_le_card hS
      exact Finset.mem_image.mpr ⟨S.card-k,Finset.mem_range.mpr (by dsimp[N];omega),by omega⟩
  have htail:(1-a)*eventProb P reciprocalBernoulli (fun S=>k≤S.card)≤pointMass P k:=by
    have h:=ht N
    rw [hsum] at h
    linarith [pointMass_nonneg P (k+N)]
  have hb:0<1-a:=by linarith
  have hdiv:eventProb P reciprocalBernoulli (fun S=>k≤S.card)≤pointMass P k/(1-a):=
    (le_div_iff₀ hb).mpr (by simpa [mul_comm] using htail)
  have hEq:pointMass P k/(1-a)=(c/(c-h))*pointMass P k:=by
    dsimp[a]
    have hch:0<c-h:=by dsimp[c];linarith
    field_simp [hc0.ne',hch.ne']
    <;> ring
  exact hdiv.trans_eq hEq

theorem universal_high_tail {T r:ℕ}{P:Finset ℕ}
    (hP:∀p∈P,p.Prime∧T<p)(hr:4≤r)
    (hh:(16*((r:ℝ)+3))^2≤harmMass P):
    eventProb P reciprocalBernoulli (fun S=>universalQuota P r≤S.card)≤
      3*universalPoint P r/(r:ℝ) := by
  let h:=harmMass P
  let u:=Real.sqrt h
  let k:=universalQuota P r
  have H:=universal_sqrt_large hr hh
  have hh0:1024≤h:=H.1
  have hu0:0<u:=Real.sqrt_pos.mpr (by linarith)
  have hu2:u^2=h:=Real.sq_sqrt (by linarith)
  have hr0:(0:ℝ)<r:=by exact_mod_cast (show 0<r by omega)
  have hklo:h+(r:ℝ)*u≤(k:ℝ):=(universalQuota_bounds hr hh).2.1
  have hkhi:(k:ℝ)≤2*h:=(universalQuota_bounds hr hh).2.2.2
  let c:ℝ:=((k+1:ℕ):ℝ)
  have hcu:c≤3*h:=by dsimp[c];push_cast;linarith
  have hcl:(r:ℝ)*u≤c-h:=by
    dsimp[c]
    push_cast
    linarith
  have hc0:0<c-h:=lt_of_lt_of_le (mul_pos hr0 hu0) hcl
  have hbound:=universal_point_tail_le (P:=P) (k:=k) (h:=h) (by linarith)
    (fun i _=>universal_point_recurrence_upper (fun p hp=>(hP p hp).1) i)
    (by dsimp[c] at hc0;linarith)
  have hratio:c/(c-h)≤3*u/(r:ℝ):=by
    calc
      _≤c/((r:ℝ)*u):=div_le_div_of_nonneg_left (by dsimp[c];positivity) (mul_pos hr0 hu0) hcl
      _≤(3*h)/((r:ℝ)*u):=div_le_div_of_nonneg_right hcu (by positivity)
      _=3*u/(r:ℝ):=by rw [←hu2];field_simp [hr0.ne',hu0.ne']
  change eventProb P reciprocalBernoulli (fun S=>k≤S.card)≤3*(u*pointMass P k)/(r:ℝ)
  calc
    _≤c/(c-h)*pointMass P k:=hbound
    _≤(3*u/(r:ℝ))*pointMass P k:=mul_le_mul_of_nonneg_right hratio (pointMass_nonneg _ _)
    _=_:=by ring

/-- Exact finite Bernoulli high-quota point and tail controls, with a
strictly positive offset-dependent constant and an absolute upper. -/
theorem universal_high_quota {T r:ℕ}{P:Finset ℕ}
    (hT:100≤T)(hP:∀p∈P,p.Prime∧T<p)(hr:4≤r)
    (hh:(16*((r:ℝ)+3))^2≤harmMass P):
    0<universalQuota P r ∧ (universalQuota P r:ℝ)≤2*harmMass P ∧
      universalLocalConstant r≤universalPoint P r ∧ universalPoint P r≤2 ∧
      eventProb P reciprocalBernoulli (fun S=>universalQuota P r≤S.card)≤
        3*universalPoint P r/(r:ℝ) := by
  obtain ⟨hpos,hlo,hhi,hcap⟩:=universalQuota_bounds hr hh
  exact ⟨hpos,hcap,universal_high_point_lower hT hP hr hh,
    (universal_high_point_upper (fun p hp=>(hP p hp).1) hr hh).trans (by norm_num),
    universal_high_tail hP hr hh⟩

#print axioms universal_point_tail_le
#print axioms universal_high_quota
end
end ESS1967
