import RecoveredRowCoverage
open Real
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
namespace FranklRecovery.Features
open Scalar FranklMaxCert

structure LateChoice where
  best:Fin 39
  keep:List (Fin 39)
def LateChoice.set (L:LateChoice):Finset (Fin 39):=insert L.best L.keep.toFinset
theorem LateChoice.ne (L:LateChoice):L.set.Nonempty:=⟨L.best,Finset.mem_insert_self _ _⟩
def LateChoice.mval (L:LateChoice)(x:ℝ):ℝ:=L.set.inf' L.ne (fun i=>lateAt i x)

theorem LateChoice.mval_eq (L:LateChoice)(x:ℝ)
    (h:∀i:Fin 39,i∉L.set→lateAt L.best x≤lateAt i x):
    L.mval x=late x:=by
  unfold LateChoice.mval late
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro i _
    by_cases hi:i∈L.set
    · exact Finset.inf'_le (fun i=>lateAt i x) hi
    · exact (Finset.inf'_le (fun i=>lateAt i x) (Finset.mem_insert_self L.best L.keep.toFinset)).trans (h i hi)
  · rw [Finset.le_inf'_iff]
    intro i _
    exact Finset.inf'_le (fun i=>lateAt i x) (Finset.mem_univ i)

def LateChoice.box (L:LateChoice)(X H:QBox):QBox:=⟨
  L.set.inf' L.ne (fun i=>(lateBoxAt X H i).lo),
  L.set.inf' L.ne (fun i=>(lateBoxAt X H i).hi)⟩

theorem LateChoice.box_sound (L:LateChoice){X H:QBox}{x:ℝ}(hx:X.Mem x)(hh:H.Mem (binEntropy x))
    : (L.box X H).Mem (L.mval x):=by
  unfold LateChoice.box QBox.Mem LateChoice.mval
  constructor
  · rw [Finset.le_inf'_iff]
    intro i hi
    exact ((Rat.cast_le (K:=ℝ)).mpr (Finset.inf'_le (fun i=>(lateBoxAt X H i).lo) hi)).trans
      (lateBoxAt_sound hx hh i).1
  · obtain ⟨i,hi,hEq⟩:=Finset.exists_mem_eq_inf' L.ne (fun i=>(lateBoxAt X H i).hi)
    change _≤((L.set.inf' L.ne (fun i=>(lateBoxAt X H i).hi):ℚ):ℝ)
    rw [hEq]
    exact (Finset.inf'_le (fun i=>lateAt i x) hi).trans (lateBoxAt_sound hx hh i).2

def LateChoice.guard (L:LateChoice)(X H:QBox):Bool:=
  (List.ofFn (fun i:Fin 39=>decide (i∈L.set ∨ (lateBoxAt X H L.best).hi≤(lateBoxAt X H i).lo))).all id

theorem LateChoice.guard_sound (L:LateChoice){X H:QBox}{x:ℝ}(hx:X.Mem x)(hh:H.Mem (binEntropy x))
    (h:L.guard X H=true):L.mval x=late x:=by
  apply L.mval_eq
  intro i hi
  unfold LateChoice.guard at h
  rw [List.all_eq_true] at h
  have C:=of_decide_eq_true (h _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  rcases C with e|e
  · contradiction
  · exact (lateBoxAt_sound hx hh L.best).2.trans
      (((Rat.cast_le (K:=ℝ)).mpr e).trans (lateBoxAt_sound hx hh i).1)

def coarseBox (j:Fin 200):QBox:=⟨(j.val:ℚ)/200,((j.val:ℚ)+1)/200⟩
theorem coarseBox_guard (j:Fin 200):0≤(coarseBox j).lo ∧ (coarseBox j).hi≤1:=by
  unfold coarseBox
  constructor
  · positivity
  · have H:(j.val:ℚ)≤199:=by exact_mod_cast (Nat.le_of_lt_succ j.isLt)
    linarith

def LateChoice.coarseCheck (L:LateChoice)(j:Fin 200):Bool:=
  match Bounds.hr (coarseBox j) with
  | none=>false
  | some H=>L.guard (coarseBox j) H

theorem LateChoice.coarse_sound (L:LateChoice)(j:Fin 200)(h:L.coarseCheck j=true)
    {x:ℝ}(x0:0≤x)(x1:x≤1)(hj:cell x=j): L.mval x=late x:=by
  have C:=(cell_bounds x0 x1)
  rw [hj] at C
  have hx:(coarseBox j).Mem x:=by
    unfold QBox.Mem coarseBox
    push_cast
    push_cast at C
    exact C
  obtain ⟨lo,hi⟩:=coarseBox_guard j
  unfold LateChoice.coarseCheck at h
  cases e:Bounds.hr (coarseBox j) with
  | none=>simp [e] at h
  | some H=>exact L.guard_sound hx (Bounds.hr_sound lo hi hx e) (by simpa [e] using h)

def lateFilteredRun (L:LateChoice)(j:Fin 200)(X:QBox)(i:Fin 25):Option QBox:=
  if i.val=6 then (Bounds.hr X).map (L.box X) else runCol j X i
theorem lateFilteredRun_sound (L:LateChoice)(j:Fin 200)(hL:L.coarseCheck j=true)
    {X:QBox}{x:ℝ}(h0:0≤X.lo)(h1:X.hi≤1)(hx:X.Mem x)(w0:0≤W x)
    (hj:cell x=j)(i:Fin 25):IBox.Sound (lateFilteredRun L j X i) (features x i):=by
  unfold lateFilteredRun
  split
  · rename_i hi
    have e:i=6:=Fin.ext hi
    subst i
    change IBox.Sound ((Bounds.hr X).map (L.box X)) (late x)
    have ⟨x0,x1⟩:=IBox.x_unit h0 h1 hx
    rw [←L.coarse_sound j hL x0 x1 hj]
    exact IBox.s_unary (fun Y e=>Bounds.hr_sound h0 h1 hx e) (L.box X) (fun Y h=>L.box_sound hx h)
  · exact runCol_sound h0 h1 hx w0 j hj i

def filteredRowGate (L:LateChoice)(R:RowEntry):Bool:=
  decide (R.a<R.b ∧ R.b≤192 ∧ 0≤(smoothBox R.j.val R.a R.b).lo ∧
    (smoothBox R.j.val R.a R.b).hi≤1) &&
  (List.ofFn (fun i=>colPass (lateFilteredRun L R.j (smoothBox R.j.val R.a R.b) i) (R.row i))).all id

def RowEntry.SemValid (R:RowEntry):Prop:=
  ∀x:ℝ,(smoothBox R.j.val R.a R.b).Mem x → cell x=R.j → 0≤W x → rowMem R.row (features x) featureScale

theorem RowEntry.semantics (R:RowEntry)(h:R.check=true):R.SemValid:=
  fun x hx hj hw=>R.sound h hx hj hw

theorem filteredRow_sound (L:LateChoice)(R:RowEntry)(hc:L.coarseCheck R.j=true)(h:filteredRowGate L R=true):
    R.SemValid:=by
  unfold filteredRowGate at h
  rw [Bool.and_eq_true] at h
  have H:=of_decide_eq_true h.1
  have H2:=List.all_eq_true.mp h.2
  intro x hx hj hw i
  exact colPass_sound (lateFilteredRun_sound L R.j hc H.2.2.1 H.2.2.2 hx hw hj i)
    (H2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩))

#print axioms LateChoice.coarse_sound
#print axioms filteredRow_sound
end FranklRecovery.Features
