module
public import NegativeCircuitWalsh
public import Mathlib.Data.Finset.Card

/-! The actual k≥5 binary circuit support is Sidon, hence sign flipping
preserves every absolute autocorrelation (not only a leading moment). -/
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

def circuitSupport (n:ℕ):Finset (H n):=
  insert 0 (insert (ones n) (Finset.univ.image axis))
lemma mem_circuitSupport {n}{x:H n}:x∈circuitSupport n ↔
    x=0∨x=ones n∨∃i:Fin n,x=axis i:=by
  simp [circuitSupport,eq_comm]
lemma circuitV_support {n}(A:ℝ){x:H n}(hx:circuitV A x≠0):x∈circuitSupport n:=by
  by_contra h
  have hz:x≠0:=fun e=>h (mem_circuitSupport.mpr (Or.inl e))
  have ho:x≠ones n:=fun e=>h (mem_circuitSupport.mpr (Or.inr (Or.inl e)))
  have ha:∀i:Fin n,x≠axis i:=fun i e=>h (mem_circuitSupport.mpr (Or.inr (Or.inr ⟨i,e⟩)))
  apply hx
  simp [circuitV,deltaVec,hz,ho,ha]

lemma support_axis_base {n}(i:Fin n){x:H n}(hx:x∈circuitSupport n)
    (ho:x≠ones n)(ha:x≠axis i):x i=0:=by
  rcases mem_circuitSupport.mp hx with rfl|rfl|⟨j,rfl⟩
  · rfl
  · exact False.elim (ho rfl)
  · have hj:i≠j:=fun h=>ha (congrArg axis h.symm)
    exact axis_off hj

/-- No four distinct members of the actual support sum to zero. -/
theorem circuit_four_nonzero {n}(hn:4≤n)(T:Finset (H n))
    (hT:T⊆circuitSupport n)(hc:T.card=4):∑x∈T,x≠0:=by
  classical
  by_cases ho:ones n∈T
  · let I:Finset (Fin n):=Finset.univ.filter (fun i=>axis i∈T.erase (ones n))
    have hI:I.card≤(T.erase (ones n)).card:=by
      apply Finset.card_le_card_of_injOn axis
      · intro i hi;exact (Finset.mem_filter.mp hi).2
      · exact axis_injective.injOn
    have hcard:(T.erase (ones n)).card=3:=by rw[Finset.card_erase_of_mem ho,hc]
    have hex:∃i:Fin n,i∉I:=by
      by_contra h;push Not at h
      have he:I=Finset.univ:=Finset.eq_univ_of_forall h
      rw[he,Finset.card_univ,Fintype.card_fin,hcard] at hI
      omega
    obtain ⟨i,hi⟩:=hex
    -- Evaluate just at the coordinate missing all selected axes.
    intro h
    have he:=congrFun h i
    rw[←Finset.sum_erase_add _ _ ho] at he
    simp only[Pi.add_apply,Finset.sum_apply,ones,Pi.zero_apply] at he
    have hz:(∑x∈T.erase (ones n),x i)=0:=by
      apply Finset.sum_eq_zero
      intro x hx
      have hxo:x≠ones n:=(Finset.mem_erase.mp hx).1
      have hxa:x≠axis i:=by
        intro h
        apply hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h▸hx⟩
      exact support_axis_base i (hT (Finset.mem_of_mem_erase hx)) hxo hxa
    rw[hz,zero_add] at he
    exact one_ne_zero he
  · have hex:∃i:Fin n,axis i∈T:=by
      by_contra hh;push Not at hh
      have hsub:T⊆({0}:Finset (H n)):=by
        intro x hx
        rcases mem_circuitSupport.mp (hT hx) with rfl|rfl|⟨i,rfl⟩
        · simp
        · exact False.elim (ho hx)
        · exact False.elim (hh i hx)
      have hcard:=Finset.card_le_card hsub
      simp [hc] at hcard
    obtain ⟨i,hi⟩:=hex
    intro h
    have he:=congrFun h i
    rw[←Finset.sum_erase_add _ _ hi] at he
    simp only[Pi.add_apply,Finset.sum_apply,axis_at,Pi.zero_apply] at he
    have hz:(∑x∈T.erase (axis i),x i)=0:=by
      apply Finset.sum_eq_zero
      intro x hx
      exact support_axis_base i (hT (Finset.mem_of_mem_erase hx))
        (fun h=>ho (h▸Finset.mem_of_mem_erase hx)) (Finset.mem_erase.mp hx).1
    rw[hz,zero_add] at he
    exact one_ne_zero he

lemma add_flip_ne {n}(a x:H n)(ha:a≠0):x+a≠x:=by
  intro h
  apply ha
  exact add_left_cancel (h.trans (add_zero x).symm)

/-- A nonzero difference has at most one unordered support pair. -/
theorem circuit_pair_unique {n}(hn:4≤n){a x y:H n}(ha:a≠0)
    (hx:x∈circuitSupport n)(hxa:x+a∈circuitSupport n)
    (hy:y∈circuitSupport n)(hya:y+a∈circuitSupport n):y=x∨y=x+a:=by
  classical
  by_contra h
  push Not at h
  obtain ⟨hyx,hyxa⟩:=h
  have hxx:x+a≠x:=add_flip_ne a x ha
  have hyy:y+a≠y:=add_flip_ne a y ha
  have hyax:y+a≠x:=by
    intro he
    apply hyxa
    calc y=(y+a)+a:=(h_add_flip y a).symm
         _=x+a:=by rw[he]
  have hyaxa:y+a≠x+a:=fun he=>hyx (add_right_cancel he)
  let T:Finset (H n):={x,x+a,y,y+a}
  have hT:T⊆circuitSupport n:=by
    intro z hz
    simp only[T,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> assumption
  have hcard:T.card=4:=by simp[T,hyx,hyxa,hxx,hyy,hyax,hyaxa,Ne.symm hyx,Ne.symm hyxa,
      Ne.symm hxx,Ne.symm hyy,Ne.symm hyax,Ne.symm hyaxa]
  apply circuit_four_nonzero hn T hT hcard
  have he:(∑z∈T,z)=x+(x+a)+y+(y+a):=by
    simp[T,hyx,hyxa,hxx,hyy,hyax,hyaxa,Ne.symm hyx,Ne.symm hyxa,
      Ne.symm hxx,Ne.symm hyy,Ne.symm hyax,Ne.symm hyaxa,add_assoc]
  rw[he]
  have hh:x+(x+a)+y+(y+a)= (x+x)+(y+y)+(a+a):=by ac_rfl
  simp only[hh,h_self,zero_add]

def autoCorr {n}(v:H n→ℝ)(a:H n):ℝ:=∑x:H n,v x*v (x+a)

def flipSign {n}(p:Fin n)(x:H n):ℝ:=if x=axis p then -1 else 1
lemma flipSign_cases {n}(p:Fin n)(x:H n):flipSign p x=1∨flipSign p x=-1:=by
  unfold flipSign;split <;> simp
lemma flipSign_sq {n}(p:Fin n)(x:H n):flipSign p x*flipSign p x=1:=by
  rcases flipSign_cases p x with h|h <;> simp[h]
lemma circuitFlip_eq_sign {n}(A:ℝ)(hn:2≤n)(p:Fin n)(x:H n):
    circuitFlip A p x=flipSign p x*circuitV A x:=circuitFlip_sign A hn p x

/-- Every shift autocorrelation changes at most by its sign. -/
theorem circuit_autocorr_sign {n}(hn:4≤n)(A:ℝ)(p:Fin n)(a:H n):
    autoCorr (circuitFlip A p) a=autoCorr (circuitV A) a ∨
    autoCorr (circuitFlip A p) a=-autoCorr (circuitV A) a:=by
  classical
  let v:=circuitV (n:=n) A
  let vp:=circuitFlip A p
  have hs:(∀x,vp x=flipSign p x*v x):=circuitFlip_eq_sign A (by omega) p
  change autoCorr vp a=autoCorr v a∨autoCorr vp a=-autoCorr v a
  by_cases ha:a=0
  · left;subst a
    unfold autoCorr
    apply Finset.sum_congr rfl
    intro x _
    simp only[add_zero,hs]
    calc
      _ = (flipSign p x*flipSign p x)*(v x*v x):=by ring
      _ = _:=by rw[flipSign_sq,one_mul]
  · by_cases hp:∃x:H n,v x≠0∧v (x+a)≠0
    · obtain ⟨x,hx,hxa⟩:=hp
      let s:=flipSign p x*flipSign p (x+a)
      have hsg:s=1∨s=-1:=by
        rcases flipSign_cases p x with h|h <;> rcases flipSign_cases p (x+a) with hh|hh <;> simp[s,h,hh]
      have he:autoCorr vp a=s*autoCorr v a:=by
        unfold autoCorr;rw[Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy:v y=0
        · simp[hs,hy]
        · by_cases hya:v (y+a)=0
          · simp[hs,hya]
          · obtain he|he:=circuit_pair_unique hn ha (circuitV_support A hx) (circuitV_support A hxa)
              (circuitV_support A hy) (circuitV_support A hya)
            · subst y;simp only[hs,s];ring
            · subst y;simp only[hs,s,h_add_flip];ring
      rcases hsg with h|h
      · left;rw[he,h,one_mul]
      · right;rw[he,h,neg_one_mul]
    · left
      push Not at hp
      have hzero:∀y:H n,v y*v (y+a)=0:=by
        intro y;by_cases hy:v y=0
        · simp[hy]
        · simp[hp y hy]
      unfold autoCorr
      rw[Finset.sum_eq_zero (fun y _=>hzero y)]
      apply Finset.sum_eq_zero
      intro y _
      rw[hs,hs]
      calc
        _=(flipSign p y*flipSign p (y+a))*(v y*v (y+a)):=by ring
        _=0:=by rw[hzero,mul_zero]

#print axioms circuit_four_nonzero
#print axioms circuit_pair_unique
#print axioms circuit_autocorr_sign
end E27
end
