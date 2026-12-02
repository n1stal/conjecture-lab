module
public import TupleRestrict
public import MarginalUniqueness
@[expose] public section
namespace GenusTutteStep
open Classical Finset
noncomputable section
set_option linter.unusedSectionVars false
variable {E:Type*}[Fintype E][DecidableEq E]

def clsIdx (m:ℕ)(i:Fin m):Fin (m+3):=Fin.castAdd 3 i
def loopIdx (m:ℕ):Fin (m+3):=Fin.natAdd m (0:Fin 3)
def coloopIdx (m:ℕ):Fin (m+3):=Fin.natAdd m (1:Fin 3)
def complementIdx (m:ℕ):Fin (m+3):=Fin.natAdd m (2:Fin 3)

theorem clsIdx_lt_clsIdx {m:ℕ}{i j:Fin m}(h:i<j):clsIdx m i<clsIdx m j:=h
theorem clsIdx_lt_loop {m:ℕ}(i:Fin m):clsIdx m i<loopIdx m:=by
  change i.val<m+0; omega
theorem clsIdx_lt_coloop {m:ℕ}(i:Fin m):clsIdx m i<coloopIdx m:=by
  change i.val<m+1; omega
theorem loop_lt_coloop (m:ℕ):loopIdx m<coloopIdx m:=by change m+0<m+1;omega
theorem coloop_lt_complement (m:ℕ):coloopIdx m<complementIdx m:=by change m+1<m+2;omega

def interT {k:ℕ}(i j:Fin k)(h:i<j):Test k:=Sum.inr (⟨(i,j),h⟩,false)
def unionT {k:ℕ}(i j:Fin k)(h:i<j):Test k:=Sum.inr (⟨(i,j),h⟩,true)

@[simp] theorem testSet_interT {k:ℕ}(A:Tuple E k)(i j:Fin k)(h:i<j):
    testSet A (interT i j h)=A i∩A j:=rfl
@[simp] theorem testSet_unionT {k:ℕ}(A:Tuple E k)(i j:Fin k)(h:i<j):
    testSet A (unionT i j h)=A i∪A j:=rfl

def crossInter (a d:ℕ)(i:Fin a)(j:Fin d):Test (a+d):=
  interT (Fin.castAdd d i) (Fin.natAdd a j) (by change i.val<a+j.val; omega)

@[simp] theorem testSet_crossInter (a d:ℕ)(A:Tuple E (a+d))(i:Fin a)(j:Fin d):
    testSet A (crossInter a d i j)=A (Fin.castAdd d i)∩A (Fin.natAdd a j):=rfl

def requestOf {X:Type*}[DecidableEq X] (J:Finset X)(d:ℕ)(j:Fin d):Option X:=
  if h:j.val<J.card then
    some ((Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm ⟨j.val,h⟩).val
  else none

theorem request_some_iff {X:Type*}[DecidableEq X](J:Finset X)(d:ℕ)(hJ:J.card≤d)(x:X):
    x∈J ↔ ∃j:Fin d,requestOf J d j=some x := by
  constructor
  · intro hx
    let e:↥J≃Fin J.card:=Fintype.equivFinOfCardEq (Fintype.card_coe J)
    let j:Fin d:=⟨(e ⟨x,hx⟩).val,by have :=(e ⟨x,hx⟩).isLt; omega⟩
    refine ⟨j,?_⟩
    have hj:j.val<J.card:=(e ⟨x,hx⟩).isLt
    unfold requestOf
    rw [dite_eq_left hj]
    change some (e.symm (e ⟨x,hx⟩)).val=some x
    simp
  · rintro ⟨j,hj⟩
    unfold requestOf at hj
    split at hj
    · rename_i hj'
      have hp:=Option.some.inj hj
      rw [←hp]
      exact ((Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm ⟨j.val,hj'⟩).property
    · contradiction

theorem union_forced {m:ℕ}(A:Fin m→Finset E)(L C B:Finset E)(J:Finset (Fin m))
    (hcover:univ.biUnion A∪L∪C=univ)
    (hI:∀i,(A i∩B).card=if i∈J then (A i).card else 0)
    (hL:(L∩B).card=0)(hC:(C∩B).card=0):
    B=J.biUnion A := by
  have hL':L∩B=∅:=card_eq_zero.mp hL
  have hC':C∩B=∅:=card_eq_zero.mp hC
  ext x
  constructor
  · intro hx
    have hmem:x∈univ.biUnion A∪L∪C:=by rw [hcover]; exact mem_univ _
    rcases mem_union.mp hmem with h|h
    · rcases mem_union.mp h with h|h
      · obtain ⟨i,_,hi⟩:=mem_biUnion.mp h
        have hJ:i∈J:=by
          by_contra hn
          have hz:=hI i
          rw [ite_eq_right hn] at hz
          have hem:=card_eq_zero.mp hz
          have :=mem_inter.mpr ⟨hi,hx⟩
          rw [hem] at this
          exact notMem_empty _ this
        exact mem_biUnion.mpr ⟨i,hJ,hi⟩
      · have :=mem_inter.mpr ⟨h,hx⟩
        rw [hL'] at this
        exact False.elim (notMem_empty _ this)
    · have :=mem_inter.mpr ⟨h,hx⟩
      rw [hC'] at this
      exact False.elim (notMem_empty _ this)
  · intro hx
    obtain ⟨i,hi,hxi⟩:=mem_biUnion.mp hx
    have he:=hI i
    rw [ite_eq_left hi] at he
    have eq:A i∩B=A i:=eq_of_subset_of_card_le inter_subset_left (by omega)
    have h:=show x∈A i∩B from eq.symm ▸ hxi
    exact (mem_inter.mp h).2

theorem union_inter_card {m:ℕ}(A:Fin m→Finset E)(J:Finset (Fin m))(i:Fin m)
    (hd:∀i j,i≠j→Disjoint (A i) (A j)):
    (A i∩J.biUnion A).card=if i∈J then (A i).card else 0 := by
  by_cases hi:i∈J
  · rw [ite_eq_left hi,inter_eq_left.mpr]
    intro x hx
    exact mem_biUnion.mpr ⟨i,hi,hx⟩
  · rw [ite_eq_right hi,card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxi,hxU⟩:=mem_inter.mp hx
    obtain ⟨j,hj,hxj⟩:=mem_biUnion.mp hxU
    exact disjoint_left.mp (hd i j (fun h=>hi (h.symm ▸ hj))) hxi hxj

theorem union_group_inter_zero {m:ℕ}(A:Fin m→Finset E)(J:Finset (Fin m))(G:Finset E)
    (hd:∀i,Disjoint G (A i)):(G∩J.biUnion A).card=0 := by
  rw [card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hxG,hxU⟩:=mem_inter.mp hx
  obtain ⟨i,_,hxi⟩:=mem_biUnion.mp hxU
  exact disjoint_left.mp (hd i) hxG hxi

end
end GenusTutteStep
