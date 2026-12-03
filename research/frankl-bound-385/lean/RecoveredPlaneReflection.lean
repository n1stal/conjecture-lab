import RecoveredLinearPlane
import FranklMaxIntervalArithmetic
open Real
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000
namespace FranklRecovery.Features
open FranklEntropy FranklMaxCert

structure IntBox where
  lo:ℤ
  hi:ℤ
  deriving DecidableEq, Repr

abbrev Row:=Fin 25→IntBox

def IntBox.hull (a b:IntBox):IntBox:=⟨min a.lo b.lo,max a.hi b.hi⟩
def IntBox.mem (b:IntBox)(v:ℝ):Prop:=(b.lo:ℝ)≤v ∧ v≤(b.hi:ℝ)
def IntBox.sub (a b:IntBox):Prop:=b.lo≤a.lo ∧ a.hi≤b.hi
instance (a b:IntBox):Decidable (a.sub b):=inferInstanceAs (Decidable (b.lo≤a.lo ∧ a.hi≤b.hi))

theorem IntBox.mem_of_sub {a b:IntBox}{v:ℝ}(h:a.sub b)(k:a.mem v):b.mem v:=by
  exact ⟨(by exact_mod_cast h.1 : (b.lo:ℝ)≤(a.lo:ℝ)).trans k.1,
    k.2.trans (by exact_mod_cast h.2 : (a.hi:ℝ)≤(b.hi:ℝ))⟩

def IntBox.prodMin (a b:IntBox):ℤ:=
  min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))

theorem IntBox.prodMin_sound {a b:IntBox}{s t:ℝ}(hs:a.mem s)(ht:b.mem t):
    (a.prodMin b:ℝ)≤s*t:=by
  have H:=QBox.mem_times
    (X:=⟨(a.lo:ℚ),(a.hi:ℚ)⟩) (Y:=⟨(b.lo:ℚ),(b.hi:ℚ)⟩)
    (x:=s) (y:=t) (by simpa [QBox.Mem,IntBox.mem] using hs)
    (by simpa [QBox.Mem,IntBox.mem] using ht)
  simpa [QBox.Mem,QBox.times,IntBox.prodMin,or_assoc] using H.1

def coefficientScale:ℤ:=100000000
def featureScale:ℤ:=10000000
def dotScale:ℤ:=coefficientScale*featureScale

def rowMem (R:Row)(X:Fin 25→ℝ)(scale:ℤ):Prop:=∀i,(R i).mem ((scale:ℝ)*X i)

def dotMin (C X:Row):ℤ:=(List.ofFn fun i=>(C i).prodMin (X i)).sum

theorem dotMin_sound (C X:Row)(a x:Fin 25→ℝ)
    (hC:rowMem C a coefficientScale)(hX:rowMem X x featureScale):
    (dotMin C X:ℝ)≤(dotScale:ℝ)*(∑i,a i*x i):=by
  unfold dotMin
  rw [List.sum_ofFn]
  push_cast
  unfold dotScale
  rw [Int.cast_mul,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h:=IntBox.prodMin_sound (hC i) (hX i)
  exact h.trans_eq (by ring)

def Row.sub (a b:Row):Prop:=∀i,(a i).sub (b i)
instance (a b:Row):Decidable (Row.sub a b):=Fintype.decidableForallFintype

theorem rowMem_of_sub {a b:Row}{v:Fin 25→ℝ}{n:ℤ}(h:Row.sub a b)(k:rowMem a v n):
    rowMem b v n:=fun i=>IntBox.mem_of_sub (h i) (k i)

inductive HullTree where
  | leaf (row:Row)
  | branch (row:Row) (left right:HullTree)

def HullTree.root : HullTree→Row
  | .leaf X=>X
  | .branch X _ _=>X

def HullTree.valid : HullTree→Bool
  | .leaf _=>true
  | .branch X L R=>decide (Row.sub L.root X) && decide (Row.sub R.root X) && L.valid && R.valid

def HullTree.member (v:Fin 25→ℝ):HullTree→Prop
  | .leaf X=>rowMem X v featureScale
  | .branch _ L R=>L.member v ∨ R.member v

theorem HullTree.member_root (T:HullTree)(x:Fin 25→ℝ)(hv:T.valid=true)(hx:T.member x):
    rowMem T.root x featureScale:=by
  induction T with
  | leaf X=>exact hx
  | branch X L R hL hR=>
    simp only [HullTree.valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨⟨⟨hl,hr⟩,vL⟩,vR⟩:=hv
    rcases hx with h|h
    · exact rowMem_of_sub hl (hL vL h)
    · exact rowMem_of_sub hr (hR vR h)

def HullTree.check (C:Row)(lower:ℤ)(T:HullTree):Bool:=
  if dotMin C T.root≥lower then true else
    match T with
    | .leaf _=>false
    | .branch _ L R=>L.check C lower && R.check C lower

theorem HullTree.check_sound (T:HullTree)(C:Row)(lower:ℤ)(a x:Fin 25→ℝ)
    (hv:T.valid=true)(hx:T.member x)(hC:rowMem C a coefficientScale)(hc:T.check C lower=true):
    (lower:ℝ)≤(dotScale:ℝ)*(∑i,a i*x i):=by
  induction T with
  | leaf X=>
    unfold HullTree.check at hc
    split at hc
    · rename_i h
      exact (by exact_mod_cast h : (lower:ℝ)≤(dotMin C (HullTree.leaf X).root:ℝ)).trans
        (dotMin_sound C X a x hC hx)
    · contradiction
  | branch X L R ihL ihR=>
    unfold HullTree.check at hc
    split at hc
    · rename_i h
      exact (by exact_mod_cast h : (lower:ℝ)≤(dotMin C (HullTree.branch X L R).root:ℝ)).trans
        (dotMin_sound C X a x hC ((HullTree.branch X L R).member_root x hv hx))
    · simp only [Bool.and_eq_true] at hc
      simp only [HullTree.valid,Bool.and_eq_true] at hv
      rcases hx with h|h
      · exact ihL hv.1.2 h hc.1
      · exact ihR hv.2 h hc.2

theorem scalar_plane_from_tree (P:Plane)(c:Endpoint)(T:HullTree)(C:Row)(lower:ℤ)
    (hv:T.valid=true)(hC:rowMem C (P.coeff c) coefficientScale)
    (hcover:∀x:ℝ,0≤x→x≤1→T.member (features x))
    (hc:T.check C lower=true):
    ∀x:ℝ,0≤x→x≤1→(lower:ℝ)/(dotScale:ℝ)≤∑i,P.coeff c i*features x i:=by
  intro x x0 x1
  have H:=T.check_sound C lower (P.coeff c) (features x) hv (hcover x x0 x1) hC hc
  apply (div_le_iff₀ (show 0<(dotScale:ℝ) by norm_num [dotScale,coefficientScale,featureScale])).mpr
  linarith only [H]

theorem weighted_plane_from_scalar {A:Type}[Fintype A](P:Plane)(c:Endpoint)(R:Law A)(x:A→ℝ)(l:ℝ)
    (hx0:∀a,0≤x a)(hx1:∀a,x a≤1)
    (h:∀y:ℝ,0≤y→y≤1→l≤∑i,P.coeff c i*features y i):
    l≤P.value c (actualProfile R x):=by
  have S:(∑a,R.mass a*l)≤∑a,R.mass a*(∑i,P.coeff c i*features (x a) i):=
    Finset.sum_le_sum (fun a _=>mul_le_mul_of_nonneg_left (h _ (hx0 a) (hx1 a)) (R.nonneg a))
  rw [←Finset.sum_mul,R.total,one_mul] at S
  unfold Plane.value
  simp_rw [profile_vec_expect,expect,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine S.trans_eq ?_
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

#print axioms scalar_plane_from_tree
#print axioms weighted_plane_from_scalar
end FranklRecovery.Features
