module
public import VolumeCoordinates
@[expose] public section
open Finset Matrix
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
set_option maxHeartbeats 2800000

def lowIndex {D:ℕ}(i:Fin (D-1)):Fin D:=⟨i.val,by have h:=i.isLt;omega⟩
def nextIndex{D:ℕ}(i:Fin (D-1)):Fin D:=⟨gapIndex i,gapIndex_lt i⟩
def finalIndex(D:ℕ)(h:0< D):Fin D:=⟨D-1,by omega⟩
def firstIndex(D:ℕ)(h:0< D):Fin D:=⟨0,h⟩

def splitFirstLast(D:ℕ)(h:0< D):Fin D≃Option (Fin (D-1)) where
  toFun r:=if e:r.val< D-1 then some ⟨r.val,e⟩ else none
  invFun r:=match r with
    | none=> finalIndex D h
    | some i=> lowIndex i
  left_inv r:=by
    by_cases e:r.val< D-1
    · simp [e,lowIndex]
    · simp [e,finalIndex];apply Fin.ext
      change D-1=r.val
      have hr:=r.isLt
      omega
  right_inv r:=by
    cases r with
    | none=> simp [finalIndex]
    | some i=> simp [lowIndex,i.isLt]

def completeSpectrum{D:ℕ}(x:Coords (D-1))(r:Fin D):ℝ:=
  if h:r.val< D-1 then x ⟨r.val,h⟩ else slack x

theorem complete_low{D:ℕ}(x:Coords (D-1))(i:Fin (D-1)):
    completeSpectrum x (lowIndex i)=x i:=by simp [completeSpectrum,lowIndex,i.isLt]
theorem complete_final{D:ℕ}(h:0< D)(x:Coords (D-1)):
    completeSpectrum x (finalIndex D h)=slack x:=by simp [completeSpectrum,finalIndex]
theorem complete_sum{D:ℕ}(h:0< D)(x:Coords (D-1)):
    (∑r,completeSpectrum x r)=1:=by
  rw [Fintype.sum_equiv (splitFirstLast D h) (completeSpectrum x) (fun i=> bary i x)]
  · simp [Fintype.sum_option,bary,slack]
  · intro r
    change (if e:r.val<D-1 then x ⟨r.val,e⟩ else slack x)=
      bary (if e:r.val<D-1 then some ⟨r.val,e⟩ else none) x
    by_cases e:r.val<D-1 <;> simp [e,bary]

theorem sum_first_last{D:ℕ}(h:0< D)(f:Fin D→ℝ):
    (∑r,f r)=f (finalIndex D h)+∑i:Fin (D-1),f (lowIndex i):=by
  let e:=splitFirstLast D h
  rw [Fintype.sum_equiv e f (fun o=>f (e.symm o)) (fun r=>congrArg f (e.symm_apply_apply r).symm)]
  simp [Fintype.sum_option,e,splitFirstLast]

theorem eq_of_first_and_sum{D:ℕ}(h:0< D){x y:Fin D→ℝ}
    (hl:∀i:Fin (D-1),x (lowIndex i)=y (lowIndex i))
    (hs:∑i,x i=∑i,y i):x=y:=by
  rw [sum_first_last h x,sum_first_last h y] at hs
  have e:(∑i:Fin (D-1),x (lowIndex i))=∑i:Fin (D-1),y (lowIndex i):=sum_congr rfl (fun i _=> hl i)
  rw [e] at hs
  have hlast:x (finalIndex D h)=y (finalIndex D h):=by linarith
  funext r
  by_cases hr:r.val< D-1
  · exact hl ⟨r.val,hr⟩
  · have rfinal:r=finalIndex D h:=by
      apply Fin.ext
      have hlt:=r.isLt
      dsimp [finalIndex];omega
    rwa [rfinal]

theorem gapSpectrum_sum{D:ℕ}(b:ℝ)(g:Coords (D-1)):
    (∑r:Fin D,gapSpectrum b g r)=(D:ℝ)*b+∑i,(gapIndex i:ℝ)*g i:=by
  unfold gapSpectrum
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  have e:(∑r:Fin D,if r.val< gapIndex i then g i else 0)=
      (∑r:Fin D,if r.val< gapIndex i then (1:ℝ) else 0)*g i:=by
    rw [sum_mul];apply sum_congr rfl;intro r _;split <;> simp_all
  rw [e,sum_fin_lt D _ (gapIndex_lt i).le]

theorem gapSpectrum_last{D:ℕ}(hd:0< D)(b:ℝ)(g:Coords (D-1)):
    gapSpectrum b g (finalIndex D hd)=b:=by
  unfold gapSpectrum
  have e:(∑i,if (finalIndex D hd).val< gapIndex i then g i else 0)=0:=by
    apply sum_eq_zero
    intro i _
    have h:=gapIndex_lt i
    have e:¬(finalIndex D hd).val< gapIndex i:=by dsimp [finalIndex];omega
    rw [ite_eq_right e]
  rw [e,add_zero]

theorem gapSpectrum_first{D:ℕ}(hd:0< D)(b:ℝ)(g:Coords (D-1)):
    gapSpectrum b g (firstIndex D hd)=b+∑i,g i:=by
  unfold gapSpectrum
  congr 1 <;> apply sum_congr rfl <;> intro i _ <;> rw [ite_eq_left (gapIndex_pos i)]

theorem gapSpectrum_adjacent{D:ℕ}(b:ℝ)(g:Coords (D-1))(i:Fin (D-1)):
    gapSpectrum b g (lowIndex i)-gapSpectrum b g (nextIndex i)=g i:=by
  calc
    _=(∑j:Fin (D-1),((if i.val< gapIndex j then g j else 0)-(if gapIndex i< gapIndex j then g j else 0))):=by
        unfold gapSpectrum lowIndex nextIndex
        rw [sum_sub_distrib];ring
    _=_:=by
      rw [sum_eq_single i]
      · simp [gapIndex]
      · intro j _ hj
        have e:j.val≠i.val:=fun h=> hj (Fin.ext h)
        unfold gapIndex
        by_cases h:j.val< i.val
        · have e1:¬i.val< j.val+1:=by omega
          have e2:¬i.val+1< j.val+1:=by omega
          rw [ite_eq_right e1,ite_eq_right e2];ring
        · have e1:i.val< j.val+1:=by omega
          have e2:i.val+1< j.val+1:=by omega
          rw [ite_eq_left e1,ite_eq_left e2];ring
      · simp

theorem zSpectrum_sum{m n:ℕ}(hm:2≤ m)(hmn:m≤ n)(z:Coords (physDim m n-1)):
    (∑r,zSpectrum m n z r)=1:=by
  let D:=physDim m n
  have d0:(D:ℝ)≠0:=by exact_mod_cast (physDim_pos hm hmn).ne'
  unfold zSpectrum
  rw [gapSpectrum_sum]
  have e:(∑i,(gapIndex i:ℝ)*zGaps m n z i)=∑i,z i:=by
    apply sum_congr rfl
    intro i _
    unfold zGaps
    have j0:(gapIndex i:ℝ)≠0:=by exact_mod_cast (gapIndex_pos i).ne'
    field_simp
  rw [e]
  unfold zMin slack
  change (D:ℝ)*((1-∑i,z i)/(D:ℝ))+∑i,z i=1
  field_simp <;> ring

def orderedChart(m n:ℕ)(z:Coords (physDim m n-1)):Coords (physDim m n-1):=
  fun i=> zSpectrum m n z (lowIndex i)
theorem complete_chart{m n:ℕ}(hm:2≤ m)(hmn:m≤ n)(z:Coords (physDim m n-1)):
    completeSpectrum (orderedChart m n z)=zSpectrum m n z:=by
  have dp:=physDim_pos hm hmn
  apply eq_of_first_and_sum dp
  · intro i;rw [complete_low];rfl
  · rw [complete_sum dp,zSpectrum_sum hm hmn]

theorem orderedChart_inj{m n:ℕ}(hm:2≤ m)(hmn:m≤ n):Function.Injective (orderedChart m n):=by
  intro z z' h
  have eq:=congrArg (completeSpectrum (D:=physDim m n)) h
  rw [complete_chart hm hmn,complete_chart hm hmn] at eq
  funext i
  have dz:=congrArg (fun x:Fin (physDim m n)→ℝ=> x (lowIndex i)-x (nextIndex i)) eq
  unfold zSpectrum at dz
  rw [gapSpectrum_adjacent,gapSpectrum_adjacent] at dz
  unfold zGaps at dz
  exact (div_left_inj₀ (show (gapIndex i:ℝ)≠0 by exact_mod_cast (gapIndex_pos i).ne')).mp dz

def orderedFull{D:ℕ}(x:Coords (D-1)):Prop:=
  (∀i,0≤ completeSpectrum x i)∧Antitone (completeSpectrum x)

theorem chart_ordered_iff{m n:ℕ}(hm:2≤ m)(hmn:m≤ n)(z:Coords (physDim m n-1)):
    orderedFull (orderedChart m n z)↔z∈simplex (physDim m n-1):=by
  unfold orderedFull
  rw [complete_chart hm hmn]
  constructor
  · rintro ⟨h,ha⟩
    have dp:0<(physDim m n:ℝ):=by exact_mod_cast physDim_pos hm hmn
    have b0:0≤ zMin m n z:=by
      have e:=h (finalIndex _ (physDim_pos hm hmn))
      unfold zSpectrum at e
      rwa [gapSpectrum_last] at e
    have hz:∀i,0≤ z i:=by
      intro i
      have hn:lowIndex i≤ nextIndex i:=by
        change i.val≤ gapIndex i
        unfold gapIndex;omega
      have hh:=sub_nonneg.mpr (ha hn)
      unfold zSpectrum at hh
      rw [gapSpectrum_adjacent] at hh
      have jp:0<(gapIndex i:ℝ):=by exact_mod_cast gapIndex_pos i
      have hh':0≤ z i/(gapIndex i:ℝ):=hh
      simpa only [zero_mul] using (le_div_iff₀ jp).mp hh'
    have sl:0≤ slack z:=by
      have e:0≤ slack z/(physDim m n:ℝ):=b0
      simpa only [zero_mul] using (le_div_iff₀ dp).mp e
    exact ⟨hz,sub_nonneg.mp sl⟩
  · intro h
    have b0:0≤ zMin m n z:=div_nonneg (slack_nonneg h) (by positivity)
    have g0:=zGaps_nonneg (m:=m) (n:=n) h.1
    exact ⟨gapSpectrum_nonneg b0 g0,gapSpectrum_antitone g0⟩

#print axioms zSpectrum_sum
#print axioms complete_chart
#print axioms chart_ordered_iff
end
end AbsoluteVolume
