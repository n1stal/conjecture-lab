import RecoveredRowEntry
import RecoveredPlaneData
import RecoveredCoreEndpoint
open Real
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
namespace FranklRecovery.Features
open Scalar FranklMaxCert
inductive RowTree where
  | leaf (entry:RowEntry)
  | branch (row:Row) (left right:RowTree)
def RowTree.toHull : RowTree→HullTree
  | .leaf E=>.leaf E.row
  | .branch R L U=>.branch R L.toHull U.toHull
def RowTree.first : RowTree→ℚ
  | .leaf E=>smoothPoint E.j.val E.a
  | .branch _ L _=>L.first
def RowTree.last : RowTree→ℚ
  | .leaf E=>smoothPoint E.j.val E.b
  | .branch _ _ R=>R.last
def RowTree.geom (j:Fin 200):RowTree→Bool
  | .leaf E=>decide (E.j=j)
  | .branch _ L R =>decide (L.last=R.first) && L.geom j && R.geom j
def RowTree.checked : RowTree→Prop
  | .leaf E=>E.check=true
  | .branch _ L R=>L.checked ∧ R.checked
theorem RowTree.cover (T:RowTree)(j:Fin 200)(hg:T.geom j=true)(hc:T.checked)
    (x:ℝ)(hx0:(T.first:ℝ)≤x)(hx1:x≤(T.last:ℝ))(hj:cell x=j)(hw:0≤W x):
      T.toHull.member (features x):=by
  induction T with
  | leaf E=>
    have he:E.j=j:=of_decide_eq_true hg
    exact E.sound hc ⟨hx0,hx1⟩ (hj.trans he.symm) hw
  | branch R L U hL hU=>
    simp only [RowTree.geom,Bool.and_eq_true,decide_eq_true_eq] at hg
    obtain ⟨⟨hadj,hgl⟩,hgu⟩:=hg
    change L.toHull.member (features x) ∨ U.toHull.member (features x)
    change (L.first:ℝ)≤x at hx0
    change x≤(U.last:ℝ) at hx1
    by_cases he:x≤(L.last:ℝ)
    · exact Or.inl (hL hgl hc.1 hx0 he)
    · have hu:(U.first:ℝ)≤x:=by rw [←hadj];exact (lt_of_not_ge he).le
      exact Or.inr (hU hgu hc.2 hu hx1)
def RowTree.spanCheck (j:Fin 200)(T:RowTree):Bool:=
  decide (T.first=(j.val:ℚ)/200 ∧ T.last=((j.val:ℚ)+1)/200) && T.geom j
theorem RowTree.pieceCover (T:RowTree)(j:Fin 200)(hspan:T.spanCheck j=true)(hc:T.checked)
    (x:ℝ)(x0:0≤x)(x1:x≤1)(hj:cell x=j)(hw:0≤W x):
      T.toHull.member (features x):=by
  unfold RowTree.spanCheck at hspan
  rw [Bool.and_eq_true] at hspan
  obtain ⟨hA,hB⟩:=of_decide_eq_true hspan.1
  have h:=cell_bounds x0 x1
  rw [hj] at h
  apply T.cover j hspan.2 hc x _ _ hj hw
  · rw [hA]
    push_cast
    exact h.1
  · rw [hB]
    push_cast
    push_cast at h
    exact h.2

theorem scalar_from_pieces (T:Fin 200→RowTree)
    (hspan:∀j,(T j).spanCheck j=true)(hchecked:∀j,(T j).checked)
    (hvalid:∀j,(T j).toHull.valid=true)
    (hbound:∀(j:Fin 24)(k:Fin 23)(i:Fin 200),
      (T i).toHull.check (coeffRowsData j k) (rowLowersData j k)=true)
    (hW:∀x:ℝ,0≤x→x≤1→0≤W x):
    ∀(j:Fin 24)(k:Fin 23)(x:ℝ),0≤x→x≤1→
      (rowLowersData j k:ℝ)/(dotScale:ℝ)≤
        ∑i,(planesData j k).toReal.coeff (epData j).toReal i*features x i:=by
  intro j k x x0 x1
  let i:=cell x
  have hx: (T i).toHull.member (features x):=(T i).pieceCover i (hspan i) (hchecked i)
    x x0 x1 rfl (hW x x0 x1)
  have hC:=coeffCheck_sound (planesData j k) (epData j) (coeffRowsData j k) (coefChecks j k)
  have H:=(T i).toHull.check_sound (coeffRowsData j k) (rowLowersData j k)
    ((planesData j k).toReal.coeff (epData j).toReal) (features x)
    (hvalid i) hx hC (hbound j k i)
  exact (div_le_iff₀ (show 0<(dotScale:ℝ) by norm_num [dotScale,coefficientScale,featureScale])).mpr
    (by linarith only [H])
#print axioms RowTree.pieceCover
#print axioms scalar_from_pieces
end FranklRecovery.Features
