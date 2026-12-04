module
public import GisinProof.PRGrid
public import GisinProof.PRRawWire
public import GisinProof.PRBorn
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Option
@[expose] public section
noncomputable section

open scoped BigOperators
namespace AllPartialPR
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 3000000

/-- Actual finite representative setting sets. Grid's last column is not an
    extra input: it is locally implemented by reversing first-column output. -/
abbrev AInput (N C:ℕ) := Fin (N+1) × Fin C
abbrev BInput (N C:ℕ) := Option (Fin N × Fin C)

def aDir (q:ℝ)(N m:ℕ) (x:AInput N (2*m)) : Vec3 :=
  rowDir q N m (2*x.1.val) x.2.val true

def bDir (q:ℝ)(N m:ℕ) (y:BInput N (2*m)) : Vec3 :=
  match y with
  | none => pole3
  | some z => rowDir q N m (2*z.1.val+1) z.2.val false

def aRep (N C r j:ℕ) (hr:r≤2*N)(ha:r%2=0)(hj:j<C) : AInput N C :=
  ⟨⟨r/2,by omega⟩,⟨j,hj⟩⟩

def bRep (N C r j:ℕ) (hr:r≤2*N)(ha:r%2=1)(hj:j<C) : BInput N C :=
  some (⟨r/2,by omega⟩,⟨j,hj⟩)

theorem aDir_rep (q:ℝ)(N m r j:ℕ) (hr:r≤2*N)(ha:r%2=0)(hj:j<2*m) :
    aDir q N m (aRep N (2*m) r j hr ha hj)=rowDir q N m r j true := by
  simp [aDir,aRep,show 2*(r/2)=r by omega]

theorem bDir_rep (q:ℝ)(N m r j:ℕ) (hr:r≤2*N)(ha:r%2=1)(hj:j<2*m) :
    bDir q N m (bRep N (2*m) r j hr ha hj)=rowDir q N m r j false := by
  simp [bDir,bRep,show 2*(r/2)+1=r by omega]

def baseWire {N C:ℕ}(a:AInput N C→Wire)(b:BInput N C→Wire)(r j:ℕ) : Wire :=
  if h:r≤2*N ∧ j<C then
    if ha:r%2=0 then a (aRep N C r j h.1 ha h.2)
    else b (bRep N C r j h.1 (by omega) h.2)
  else 0

theorem base_even {N C:ℕ}(a:AInput N C→Wire)(b:BInput N C→Wire)
    {r j:ℕ}(hr:r≤2*N)(ha:r%2=0)(hj:j<C) :
    baseWire a b r j=a (aRep N C r j hr ha hj) := by
  simp [baseWire,hr,ha,hj]

theorem base_odd {N C:ℕ}(a:AInput N C→Wire)(b:BInput N C→Wire)
    {r j:ℕ}(hr:r≤2*N)(ha:r%2=1)(hj:j<C) :
    baseWire a b r j=b (bRep N C r j hr ha hj) := by
  simp [baseWire,hr,ha,hj]

def liftGrid {N C:ℕ}(hC:0<C)(a:AInput N C→Wire)(b:BInput N C→Wire) : GridWire (2*N) C where
  v r j:=if j=C then flip (baseWire a b (2*N-r) 0) else baseWire a b r j
  pole:=b none
  opposite:=by
    intro r hr
    simp [show 0≠C by omega]

theorem lift_even_rep {q:ℝ}(hq:0<q){N m K:ℕ}(hm:0<m)
    (a:Fin K→AInput N (2*m)→Wire)(b:Fin K→BInput N (2*m)→Wire)
    {r j:ℕ}(hr:r≤2*N)(ha:r%2=0)(hj:j≤2*m) :
    ∃ x:AInput N (2*m),∃ f:Bool,
      (∀ z, (liftGrid (show 0<2*m by omega) (a z) (b z)).v r j =
        if f then flip (a z x) else a z x) ∧
      rowDir q N m r j true = if f then neg3 (aDir q N m x) else aDir q N m x := by
  by_cases h:j=2*m
  · subst j
    let x:=aRep N (2*m) (2*N-r) 0 (by omega) (by omega) (by omega)
    refine ⟨x,true,?_,?_⟩
    · intro z
      simp only [liftGrid,ite_eq_left rfl,ite_true]
      rw [base_even (a z) (b z) (by omega) (by omega) (by omega)]
    · simp only [ite_true]
      rw [rowDir_opposite hq hm hr]
      apply congrArg neg3
      exact (aDir_rep q N m (2*N-r) 0 (by omega) (by omega) (by omega)).symm
  · let x:=aRep N (2*m) r j hr ha (by omega)
    refine ⟨x,false,?_,?_⟩
    · intro z
      simp only [liftGrid,h,ite_false]
      exact base_even _ _ hr ha (by omega)
    · simpa [x] using (aDir_rep q N m r j hr ha (by omega)).symm

theorem lift_odd_rep {q:ℝ}(hq:0<q){N m K:ℕ}(hm:0<m)
    (a:Fin K→AInput N (2*m)→Wire)(b:Fin K→BInput N (2*m)→Wire)
    {r j:ℕ}(hr:r≤2*N)(ha:r%2=1)(hj:j≤2*m) :
    ∃ y:BInput N (2*m),∃ f:Bool,
      (∀ z, (liftGrid (show 0<2*m by omega) (a z) (b z)).v r j =
        if f then flip (b z y) else b z y) ∧
      rowDir q N m r j false = if f then neg3 (bDir q N m y) else bDir q N m y := by
  by_cases h:j=2*m
  · subst j
    let y:=bRep N (2*m) (2*N-r) 0 (by omega) (by omega) (by omega)
    refine ⟨y,true,?_,?_⟩
    · intro z
      simp only [liftGrid,ite_eq_left rfl,ite_true]
      rw [base_odd (a z) (b z) (by omega) (by omega) (by omega)]
    · simp only [ite_true]
      rw [rowDir_opposite hq hm hr]
      apply congrArg neg3
      exact (bDir_rep q N m (2*N-r) 0 (by omega) (by omega) (by omega)).symm
  · let y:=bRep N (2*m) r j hr ha (by omega)
    refine ⟨y,false,?_,?_⟩
    · intro z
      simp only [liftGrid,h,ite_false]
      exact base_odd _ _ hr ha (by omega)
    · simpa [y] using (bDir_rep q N m r j hr ha (by omega)).symm

def avgCount {K:ℕ}(w:Fin K→ℝ)(f g:Fin K→Wire)(a b:Bool) :=
  ∑ z,w z*((count (f z) (g z) a b:ℝ)/2)

theorem avg_swap {K:ℕ}(w:Fin K→ℝ)(f g:Fin K→Wire)(a b:Bool) :
    avgCount w f g a b=avgCount w g f b a := by
  unfold avgCount
  apply Finset.sum_congr rfl
  intro z hz
  rw [count_swap]

theorem twice_avg {K:ℕ}(w:Fin K→ℝ)(f g:Fin K→Wire)(a b:Bool) :
    (∑ z,w z*(count (f z) (g z) a b:ℝ))=2*avgCount w f g a b := by
  unfold avgCount
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  ring

theorem match_grid_AB {q:ℝ}(hq:0<q){N m K:ℕ}(hm:0<m)
    (w:Fin K→ℝ)(a:Fin K→AInput N (2*m)→Wire)(b:Fin K→BInput N (2*m)→Wire)
    (hP:∀ x y o p, bornFormula q (aDir q N m x) (bDir q N m y) o p =
      avgCount w (fun z=>a z x) (fun z=>b z y) o p)
    {r s j k:ℕ}(hr:r≤2*N)(hs:s≤2*N)(ha:r%2=0)(hb:s%2=1)
    (hj:j≤2*m)(hk:k≤2*m)(o p:Bool) :
    avgCount w
      (fun z=>(liftGrid (show 0<2*m by omega) (a z) (b z)).v r j)
      (fun z=>(liftGrid (show 0<2*m by omega) (a z) (b z)).v s k) o p =
      bornFormula q (rowDir q N m r j true) (rowDir q N m s k false) o p := by
  obtain ⟨x,f,hx,hdx⟩:=lift_even_rep hq hm a b hr ha hj
  obtain ⟨y,g,hy,hdy⟩:=lift_odd_rep hq hm a b hs hb hk
  unfold avgCount at *
  cases f <;> cases g <;>
    simp [hx,hy,hdx,hdy,count_flip_left,count_flip_right,
      formula_neg_left,formula_neg_right] <;>
    rw [hP]

theorem match_grid_up {q:ℝ}(hq:0<q){N m K:ℕ}(hm:0<m)
    (w:Fin K→ℝ)(a:Fin K→AInput N (2*m)→Wire)(b:Fin K→BInput N (2*m)→Wire)
    (hP:∀ x y o p, bornFormula q (aDir q N m x) (bDir q N m y) o p =
      avgCount w (fun z=>a z x) (fun z=>b z y) o p)
    {r j k:ℕ}(hr:r<2*N)(hj:j≤2*m)(hk:k≤2*m) :
    (∑ z,w z*(badCount
      ((liftGrid (show 0<2*m by omega) (a z) (b z)).v r j)
      ((liftGrid (show 0<2*m by omega) (a z) (b z)).v (r+1) k):ℝ)) =
      2*bornFormula q (rowDir q N m r j (rowAlice r))
        (rowDir q N m (r+1) k (!rowAlice r)) true false := by
  unfold badCount
  rw [twice_avg]
  by_cases ha:r%2=0
  · have hb:(r+1)%2=1:=by omega
    simp only [rowAlice,ha,decide_true,Bool.not_true]
    rw [match_grid_AB hq hm w a b hP (by omega) (by omega) ha hb hj hk]
  · have hb:r%2=1:=by omega
    have hc:(r+1)%2=0:=by omega
    simp only [rowAlice,ha,decide_false,Bool.not_false]
    rw [avg_swap,match_grid_AB hq hm w a b hP (by omega) (by omega) hc hb hk hj]
    rw [formula_swap q (rowDir q N m (r+1) k true)]

theorem match_grid_north {q:ℝ}(hq:0<q){N m K:ℕ}(hm:0<m)
    (w:Fin K→ℝ)(a:Fin K→AInput N (2*m)→Wire)(b:Fin K→BInput N (2*m)→Wire)
    (hP:∀ x y o p, bornFormula q (aDir q N m x) (bDir q N m y) o p =
      avgCount w (fun z=>a z x) (fun z=>b z y) o p)
    {j:ℕ}(hj:j≤2*m)(o p:Bool) :
    avgCount w
      (fun z=>(liftGrid (show 0<2*m by omega) (a z) (b z)).v (2*N) j)
      (fun z=>b z none) o p =
      bornFormula q (rowDir q N m (2*N) j true) pole3 o p := by
  obtain ⟨x,f,hx,hdx⟩:=lift_even_rep hq hm a b (r:=2*N) (j:=j) le_rfl (by omega) hj
  unfold avgCount at *
  cases f <;>
    simp [hx,hdx,count_flip_left,formula_neg_left] <;>
    simpa [bDir] using (hP x none _ p).symm

theorem match_grid_south {q:ℝ}(hq:0<q){N m K:ℕ}(hm:0<m)
    (w:Fin K→ℝ)(a:Fin K→AInput N (2*m)→Wire)(b:Fin K→BInput N (2*m)→Wire)
    (hP:∀ x y o p, bornFormula q (aDir q N m x) (bDir q N m y) o p =
      avgCount w (fun z=>a z x) (fun z=>b z y) o p)
    {j:ℕ}(hj:j≤2*m)(o p:Bool) :
    avgCount w (fun z=>flip (b z none))
      (fun z=>(liftGrid (show 0<2*m by omega) (a z) (b z)).v 0 j) o p =
      bornFormula q (neg3 pole3) (rowDir q N m 0 j true) o p := by
  obtain ⟨x,f,hx,hdx⟩:=lift_even_rep hq hm a b (r:=0) (j:=j) (by omega) (by omega) hj
  rw [avg_swap]
  rw [formula_swap]
  unfold avgCount at *
  cases f <;>
    simp [hx,hdx,count_flip_left,count_flip_right,formula_neg_left,formula_neg_right] <;>
    simpa [bDir] using (hP x none _ (!o)).symm

#print axioms match_grid_up
end AllPartialPR
