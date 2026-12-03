module
public import VolumeCoordinates
@[expose] public section
open Finset MeasureTheory Set
open scoped BigOperators
namespace AbsoluteVolume
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option maxHeartbeats 3200000

def shellK(m:ℕ):ℝ:=32*(m:ℝ)^8*((m:ℝ)+1)
def geometricGood(m n:ℕ)(c:ℝ):Set (Coords (physDim m n-1)):=
  simplexGood (edgeBarySet m (physDim m n)) (c/(physDim m n:ℝ))
    (shellK m*c^2/(physDim m n:ℝ)^2)

theorem center_rate_upper{m n:ℕ}(hm:2≤ m)(i:Fin (physDim m n-1))
    (hi:central m (physDim m n) (gapIndex i)):
    outerRate m n i≤((m:ℝ)+1)*(physDim m n:ℝ)/2:=by
  rw [rate_center hm i hi,alpha]
  have jD:(gapIndex i:ℝ)≤(physDim m n:ℝ):=by exact_mod_cast (gapIndex_lt i).le
  linarith

theorem edge_rate_weight{m n:ℕ}(hm:2≤ m)(hmn:m≤ n)(i:Fin (physDim m n-1))
    (he:¬central m (physDim m n) (gapIndex i)):
    gapTail m (physDim m n) (gapIndex i)≤2/(n:ℝ)*outerRate m n i:=by
  have np:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have nn:(2:ℝ)≤ n:=by exact_mod_cast hm.trans hmn
  by_cases h:gapIndex i<negCount m
  · rw [gapTail,ite_eq_left h,rate_head hm i h]
    have e:(1:ℝ)≤(2/(n:ℝ))*(1+(n:ℝ)):=by
      have e0:(n:ℝ)≤2*(1+(n:ℝ)):=by linarith
      calc
        (1:ℝ)≤2*(1+(n:ℝ))/(n:ℝ):=(le_div_iff₀ np).2 (by simpa using e0)
        _=2/(n:ℝ)*(1+(n:ℝ)):=by ring
    have j0:0≤(gapIndex i:ℝ):=by positivity
    linarith only [mul_le_mul_of_nonneg_right e j0]
  · have ht:physDim m n-posCount m<gapIndex i:=by
      by_contra! h'
      exact he ⟨not_lt.mp h,h'⟩
    rw [gapTail,ite_eq_right h,ite_eq_right (not_le.mpr ht),rate_tail hm hmn i ht]
    have e:(1:ℝ)≤(2/(n:ℝ))*((n:ℝ)-1):=by
      have e0:(n:ℝ)≤2*((n:ℝ)-1):=by linarith
      calc
        (1:ℝ)≤2*((n:ℝ)-1)/(n:ℝ):=(le_div_iff₀ np).2 (by simpa using e0)
        _=2/(n:ℝ)*((n:ℝ)-1):=by ring
    have j0:0≤(physDim m n:ℝ)-(gapIndex i:ℝ):=by
      apply sub_nonneg.mpr;exact_mod_cast (gapIndex_lt i).le
    linarith only [mul_le_mul_of_nonneg_right e j0]

theorem gapL_sum_center{m D:ℕ}(g:Coords (D-1)):
    gapL m D g=∑i∈centerSet m D,g i:=by
  unfold gapL centerSet
  rw [Finset.sum_filter]
theorem gapM_sum_edges{m D:ℕ}(g:Coords (D-1)):
    gapM m D g=∑i∈edgeSet m D,gapTail m D (gapIndex i)*g i:=by
  unfold gapM edgeSet
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h:central m D (gapIndex i)
  · rw [ite_eq_right (not_not_intro h),gapTail,ite_eq_right (not_lt.mpr h.1),ite_eq_left h.2,zero_mul]
  · rw [ite_eq_left h]

theorem gapB_lower{m D:ℕ}(hm:2≤ m)(hD:m*m≤ D)(g:Coords (D-1))(hg:∀i,0≤ g i):
    alpha m*gapL m D g-gapM m D g≤ gapB m D g:=by
  have mp:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  have hd:negCount m+posCount m≤ D:=(counts_sum m).trans_le hD
  have point(i:Fin (D-1)):
      alpha m*(if central m D (gapIndex i) then g i else 0)-gapTail m D (gapIndex i)*g i≤
        gapH m D (gapIndex i)/(m:ℝ)*g i:=by
    let j:=gapIndex i
    by_cases h:j<negCount m
    · have hc:¬central m D j:=fun e=>(not_lt.mpr e.1) h
      rw [ite_eq_right hc,gapTail,ite_eq_left h,gapH,ite_eq_left h]
      have g0:=hg i
      have c0:0≤(j:ℝ)/(m:ℝ):=by positivity
      have jg:0≤(j:ℝ)*g i:=by positivity
      have cg:0≤((j:ℝ)/(m:ℝ))*g i:=mul_nonneg c0 g0
      linarith
    by_cases ht:j≤ D-posCount m
    · have hc:central m D j:=⟨not_lt.mp h,ht⟩
      rw [ite_eq_left hc,gapTail,ite_eq_right h,ite_eq_left ht,h_central_div hm hc]
      simp
    · have hc:¬central m D j:=fun e=>ht e.2
      rw [ite_eq_right hc,gapTail,ite_eq_right h,ite_eq_right ht,gapH,ite_eq_right h,ite_eq_right ht]
      have jd:(j:ℝ)+1≤ D:=by
        have e:=Nat.succ_le_of_lt (gapIndex_lt i)
        exact_mod_cast e
      have inner: -((D:ℝ)-j)≤((D:ℝ)-j-(m:ℝ))/(m:ℝ):=by
        apply (le_div_iff₀ mp).2
        nlinarith [mul_nonneg mp.le (show 0≤(D:ℝ)-j-1 by linarith)]
      have v:=mul_le_mul_of_nonneg_right inner (hg i)
      linarith
  have u:=sum_le_sum (s:=univ) (fun i _=>point i)
  rw [sum_sub_distrib,←Finset.mul_sum] at u
  exact u

/-- All genuine states in the fixed-cutoff region obey the deterministic
central-gap and edge-mass bounds uniformly as n grows. -/
theorem actual_gap_bounds{m n:ℕ}(hm:2≤ m)(hmn:m≤ n){c:ℝ}(hc:0<c)
    (z:Coords (physDim m n-1))
    (hz:diagScale (outerCoeff m n) z∈geometricGood m n c)
    (hsmall:((m*m-1:ℕ):ℝ)*(c/(physDim m n:ℝ))≤1/2):
    let D:=physDim m n
    let g:=zGaps m n z
    (∀i,0≤ g i)∧1/(((m:ℝ)+1)*(D:ℝ))≤ gapL m D g ∧
      gapM m D g≤2*(m:ℝ)^3*c/(D:ℝ)^2:=by
  dsimp
  let D:=physDim m n
  let g:=zGaps m n z
  let w:=diagScale (outerCoeff m n) z
  have hmD:m*m≤ D:=by dsimp [D];rw [dim_eq];exact Nat.mul_le_mul_left m hmn
  have dp:0<(D:ℝ):=by exact_mod_cast physDim_pos hm hmn
  have mp:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  have np:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hp:0<c/(D:ℝ):=div_pos hc dp
  have hw:w∈simplex (D-1):=hz.1
  have hedges:∀i∈edgeBarySet m D,bary i w≤ c/(D:ℝ):=hz.2.1
  have g0:∀i,0≤ g i:=zGaps_nonneg ((scale_nonneg_iff (coeff_pos hm hmn)).1 hw.1)
  have hmass:=center_mass_lower hm hmD w hw (c/(D:ℝ)) hp.le hedges hsmall
  have centerBound:(∑i∈centerSet m D,w i)≤((m:ℝ)+1)*(D:ℝ)/2*gapL m D g:=by
    rw [gapL_sum_center,Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    have h:central m D (gapIndex i):=by simpa [centerSet] using hi
    dsimp [w]
    rw [scale_gap_value]
    exact mul_le_mul_of_nonneg_right (center_rate_upper hm i h) (g0 i)
  have Llower:1/(((m:ℝ)+1)*(D:ℝ))≤ gapL m D g:=by
    apply (div_le_iff₀ (by positivity:0<((m:ℝ)+1)*(D:ℝ))).2
    nlinarith only [hmass,centerBound]
  have edgeBound:(∑i∈edgeSet m D,w i)≤((edgeSet m D).card:ℝ)*(c/(D:ℝ)):=by
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro i hi
    exact hedges (some i) (edge_some_mem hi)
  have MM:gapM m D g≤(2/(n:ℝ))*(∑i∈edgeSet m D,w i):=by
    rw [gapM_sum_edges,Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    have h:¬central m D (gapIndex i):=by simpa [edgeSet] using hi
    have e:=mul_le_mul_of_nonneg_right (edge_rate_weight hm hmn i h) (g0 i)
    dsimp [w]
    rw [scale_gap_value]
    simpa only [mul_assoc] using e
  have hc2:((edgeSet m D).card:ℝ)≤(m:ℝ)^2:=by
    have he:=card_edgeSet hm hmD
    have hl:(edgeSet m D).card≤ m*m:=by rw [he];omega
    exact_mod_cast (show (edgeSet m D).card≤m^2 by simpa [pow_two] using hl)
  have dR:(D:ℝ)=(m:ℝ)*(n:ℝ):=by exact_mod_cast dim_eq m n
  have maxM:gapM m D g≤2*(m:ℝ)^3*c/(D:ℝ)^2:=by
    calc
      _≤(2/(n:ℝ))*((∑i∈edgeSet m D,w i)):=MM
      _≤(2/(n:ℝ))*((m:ℝ)^2*(c/(D:ℝ))):=
        mul_le_mul_of_nonneg_left
          (edgeBound.trans (mul_le_mul_of_nonneg_right hc2 hp.le)) (by positivity)
      _=_:=by rw [dR];field_simp <;> ring
  exact ⟨g0,Llower,maxM⟩

#print axioms gapB_lower
#print axioms actual_gap_bounds
end
end AbsoluteVolume
