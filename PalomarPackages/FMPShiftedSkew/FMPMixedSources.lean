module
public import FMPShapeGeometry
public import FMPLGV
public import FMPRowPath
@[expose] public section
namespace FMPShifted
noncomputable section
open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

def MixedSources (S:Shape) (t:ℕ) :=
  {h:Fin S.n→ℕ // StrictMono h ∧ (∀i,i.val≤h i∧h i≤t-1+i.val) ∧ ∀i,i.val<S.r→h i=i.val}

instance (S:Shape) (t:ℕ):Finite (MixedSources S t) :=
  Finite.of_injective (fun h:MixedSources S t=>fun i:Fin S.n=>
    (⟨h.val i,by have h1:=(h.property.2.1 i).2;have h2:=i.isLt;omega⟩:Fin (t+S.n+1)))
    (fun h h' he=>Subtype.ext (funext fun i=>congrArg Fin.val (congrFun he i)))

noncomputable instance (S:Shape) (t:ℕ):Fintype (MixedSources S t):=Fintype.ofFinite _

def sourceX (S:Shape) (i:Fin S.n):ℕ:=if i.val<S.r then S.M i.val else 1

theorem sourceX_pos (S:Shape) (i:Fin S.n):0<sourceX S i:=by
  unfold sourceX
  split
  · exact S.inner_pos _ (by assumption)
  · decide

theorem sourceX_ge_inner (S:Shape) (i:Fin S.n):S.M i.val≤sourceX S i:=by
  unfold sourceX
  split
  · exact le_rfl
  · rename_i hi
    rw [S.inner_zero _ (by omega)]
    decide

theorem sourceX_le_outer (S:Shape) (i:Fin S.n):sourceX S i≤S.L i.val:=by
  unfold sourceX
  split
  · exact (S.nonempty _ i.isLt).le
  · exact S.outer_pos _ i.isLt

theorem sourceX_antitone (S:Shape):Antitone (sourceX S):=by
  intro i j hij
  by_cases hi:i.val<S.r
  · by_cases hj:j.val<S.r
    · by_cases he:i=j
      · subst j;exact le_rfl
      · have hlt:i.val<j.val:=lt_of_le_of_ne hij (fun h=>he (Fin.ext h))
        simp [sourceX,hi,hj,(S.inner_strict _ _ hlt hj).le]
    · have hp:=S.inner_pos _ hi
      simp only [sourceX,ite_eq_left hi,ite_eq_right hj]
      omega
  · have hj:¬j.val<S.r:=by have hh:i.val≤ j.val:=hij;omega
    simp [sourceX,hi,hj]

def shapeSrc (S:Shape) {t:ℕ} (h:MixedSources S t) (i:Fin S.n):Point:=
  (sourceX S i,h.val i)
def shapeSink (S:Shape) (t:ℕ) (i:Fin S.n):Point:=(S.L i.val,t-1+i.val)

theorem shapeSrc_x_antitone (S:Shape) {t:ℕ} (h:MixedSources S t):
    Antitone (fun i=>(shapeSrc S h i).1):=sourceX_antitone S
theorem shapeSrc_y_strict (S:Shape) {t:ℕ} (h:MixedSources S t):
    StrictMono (fun i=>(shapeSrc S h i).2):=h.property.1
theorem shapeSink_x_strict (S:Shape) (t:ℕ):
    StrictAnti (fun i=>(shapeSink S t i).1):=by
  intro i j hij
  exact S.outer_strict _ _ hij j.isLt
theorem shapeSink_y_strict (S:Shape) (t:ℕ):
    StrictMono (fun i=>(shapeSink S t i).2):=by
  intro i j hij
  change t-1+i.val<t-1+j.val
  exact Nat.add_lt_add_left hij _

def diagCell (S:Shape) (i:Fin S.n) (hi:S.r≤ i.val):S.Cell:=
  S.mkCell i.val 1 i.isLt (by rw [S.inner_zero _ hi];decide) (S.outer_pos _ i.isLt)

def stepCell (S:Shape) (i:Fin S.n) (j:Fin (S.L i.val-sourceX S i)):S.Cell:=
  S.mkCell i.val (sourceX S i+j.val+1) i.isLt
    (by have h:=sourceX_ge_inner S i;omega)
    (by have h:=sourceX_le_outer S i;have hj:=j.isLt;omega)

@[simp] theorem diagCell_row (S:Shape) (i:Fin S.n) (hi:S.r≤ i.val):Shape.row (diagCell S i hi)=i.val:=rfl
@[simp] theorem diagCell_relcol (S:Shape) (i:Fin S.n) (hi:S.r≤ i.val):Shape.relcol (diagCell S i hi)=1:=rfl
@[simp] theorem stepCell_row (S:Shape) (i:Fin S.n) (j:Fin (S.L i.val-sourceX S i)):
    Shape.row (stepCell S i j)=i.val:=rfl
@[simp] theorem stepCell_relcol (S:Shape) (i:Fin S.n) (j:Fin (S.L i.val-sourceX S i)):
    Shape.relcol (stepCell S i j)=sourceX S i+j.val+1:=rfl

def fillingHeight (S:Shape) {t:ℕ} (f:S.OrderMaps t) (i:Fin S.n):ℕ:=
  if hi:S.r≤ i.val then (f.val (diagCell S i hi)).val+i.val else i.val

theorem fillingHeight_bounds (S:Shape) {t:ℕ} (f:S.OrderMaps t) (i:Fin S.n):
    i.val≤fillingHeight S f i∧fillingHeight S f i≤t-1+i.val:=by
  unfold fillingHeight
  split
  · rename_i hi
    have hv:=(f.val (diagCell S i hi)).isLt
    omega
  · omega

theorem fillingHeight_fixed (S:Shape) {t:ℕ} (f:S.OrderMaps t) (i:Fin S.n) (hi:i.val<S.r):
    fillingHeight S f i=i.val:=by
  simp [fillingHeight,show ¬S.r≤ i.val by omega]

theorem fillingHeight_free (S:Shape) {t:ℕ} (f:S.OrderMaps t) (i:Fin S.n) (hi:S.r≤ i.val):
    fillingHeight S f i=(f.val (diagCell S i hi)).val+i.val:=by simp [fillingHeight,hi]

theorem fillingHeight_strict (S:Shape) {t:ℕ} (f:S.OrderMaps t):
    StrictMono (fillingHeight S f):=by
  intro i j hij
  have hlt:i.val<j.val:=hij
  by_cases hi:i.val<S.r
  · rw [fillingHeight_fixed S f i hi]
    exact hlt.trans_le (fillingHeight_bounds S f j).1
  · have hif:S.r≤ i.val:=by omega
    have hjf:S.r≤ j.val:=by omega
    rw [fillingHeight_free S f i hif,fillingHeight_free S f j hjf]
    have hm:f.val (diagCell S i hif)≤f.val (diagCell S j hjf):=
      f.property _ _ ((S.cellLE_iff _ _).mpr (by simp only [diagCell_row,diagCell_relcol];omega))
    have hm':(f.val (diagCell S i hif)).val≤(f.val (diagCell S j hjf)).val:=hm
    omega

def fillSourceChoices (S:Shape) {t:ℕ} (f:S.OrderMaps t):MixedSources S t:=
  ⟨fillingHeight S f,fillingHeight_strict S f,fillingHeight_bounds S f,fillingHeight_fixed S f⟩

def fillRowHeights (S:Shape) {t:ℕ} (f:S.OrderMaps t) (i:Fin S.n):
    RowHeights (shapeSrc S (fillSourceChoices S f) i) (shapeSink S t i) := by
  let P:=shapeSrc S (fillSourceChoices S f) i
  let Q:=shapeSink S t i
  change RowHeights P Q
  let h:Fin (Q.1-P.1)→ℕ:=fun j=>(f.val (stepCell S i j)).val+i.val
  refine ⟨h,?_,?_,sourceX_le_outer S i,(fillingHeight_bounds S f i).2⟩
  · intro j k hjk
    change Fin (S.L i.val-sourceX S i) at j k
    have hlt:j.val≤k.val:=hjk
    have hm:f.val (stepCell S i j)≤f.val (stepCell S i k):=
      f.property _ _ ((S.cellLE_iff _ _).mpr (by simp only [stepCell_row,stepCell_relcol];omega))
    have hh:(f.val (stepCell S i j)).val≤(f.val (stepCell S i k)).val:=hm
    change (f.val (stepCell S i j)).val+i.val≤(f.val (stepCell S i k)).val+i.val
    omega
  · intro j
    change Fin (S.L i.val-sourceX S i) at j
    have hj:=(f.val (stepCell S i j)).isLt
    change fillingHeight S f i≤(f.val (stepCell S i j)).val+i.val ∧
      (f.val (stepCell S i j)).val+i.val≤t-1+i.val
    refine ⟨?_,by omega⟩
    by_cases hi:i.val<S.r
    · rw [fillingHeight_fixed S f i hi]
      omega
    · have hif:S.r≤ i.val:=by omega
      rw [fillingHeight_free S f i hif]
      have hm:f.val (diagCell S i hif)≤f.val (stepCell S i j):=
        f.property _ _ ((S.cellLE_iff _ _).mpr (by simp only [diagCell_row,diagCell_relcol,stepCell_row,stepCell_relcol];omega))
      have hmv:(f.val (diagCell S i hif)).val≤(f.val (stepCell S i j)).val:=hm
      omega

def fillPaths (S:Shape) {t:ℕ} (f:S.OrderMaps t):
    PathFamily (shapeSrc S (fillSourceChoices S f)) (shapeSink S t) (Equiv.refl _) :=
  fun i=>heightsToPath _ _ (fillRowHeights S f i)

theorem fillPaths_stepHeight (S:Shape) {t:ℕ} (f:S.OrderMaps t) (i:Fin S.n)
    (j:Fin (S.L i.val-sourceX S i)):
    stepHeight _ _ (fillPaths S f i) j=(f.val (stepCell S i j)).val+i.val := by
  exact congrFun (congrArg Subtype.val (pathToHeights_right_inv _ _ (fillRowHeights S f i))) j

end
end FMPShifted
