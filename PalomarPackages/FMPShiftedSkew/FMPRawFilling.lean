module
public import FMPRawShape
public import Mathlib.Data.Fin.Rev
@[expose] public section
namespace FMPShifted
noncomputable section
set_option maxHeartbeats 1000000
variable (S:RawShape)

theorem RawShape.relcol_pos (x:S.Cell):0< RawShape.relcol x :=Nat.zero_lt_of_lt x.2.property
theorem RawShape.relcol_le (x:S.Cell):RawShape.relcol x≤ S.L (RawShape.row x):=by
  have h:=x.2.val.isLt
  exact Nat.le_of_lt_succ h

theorem RawShape.cellLE_iff (x y:S.Cell):RawShape.cellLE x y↔
    RawShape.row x≤ RawShape.row y ∧ RawShape.row x+ RawShape.relcol x≤ RawShape.row y+ RawShape.relcol y:=by
  unfold RawShape.cellLE RawShape.col
  have hx:=S.relcol_pos x
  have hy:=S.relcol_pos y
  omega

theorem RawShape.cell_ext (x y:S.Cell)(hr:RawShape.row x=RawShape.row y)
    (hc:RawShape.relcol x=RawShape.relcol y):x=y:=by
  apply S.skewEquiv.symm.injective
  apply Subtype.ext
  apply S.outerShape.cell_ext
  · exact hr
  · exact hc

def RawShape.mkCell (i b:ℕ) (hi:i< S.n) (hm:S.M i< b) (hl:b≤ S.L i):S.Cell :=
  ⟨⟨i,hi⟩,⟨⟨b,Nat.lt_succ_of_le hl⟩,hm⟩⟩

theorem RawShape.corner (x y:S.Cell)(hxy:RawShape.cellLE x y):
    ∃ z:S.Cell,RawShape.row z=RawShape.row x ∧ RawShape.col z=RawShape.col y ∧
      RawShape.relcol x≤ RawShape.relcol z :=by
  let i:=RawShape.row x
  let j:=RawShape.row y
  let c:=j+ RawShape.relcol y
  have hxy':=(S.cellLE_iff x y).mp hxy
  have hi:i< S.n:=x.1.isLt
  have hj:j< S.n:=y.1.isLt
  have houter:=S.outerShape.outer_endpoint_mono i j hxy'.1 hj
  have hx:S.M i< RawShape.relcol x:=x.2.property
  have hy:RawShape.relcol y≤ S.L j:=S.relcol_le y
  have hzM:S.M i< c-i:=by dsimp [c,i,j] at *;omega
  have hzL:c-i≤ S.L i:=by
    change j+ S.L j≤ i+ S.L i at houter
    dsimp [c,i,j] at *
    omega
  let z:=S.mkCell i (c-i) hi hzM hzL
  refine ⟨z,rfl,?_,?_⟩
  · change i+(c-i)-1=j+ RawShape.relcol y-1
    dsimp [c,i,j]
    omega
  · change RawShape.relcol x≤ c-i
    dsimp [c,i,j]
    omega

def RawShape.RowDec {t:ℕ}(f:S.Cell→Fin t):Prop:=
  ∀x y,RawShape.row x=RawShape.row y→RawShape.relcol x≤ RawShape.relcol y→f y≤ f x
def RawShape.ColDec {t:ℕ}(f:S.Cell→Fin t):Prop:=
  ∀x y,RawShape.col x=RawShape.col y→RawShape.row x≤ RawShape.row y→f y≤ f x

theorem RawShape.dec_iff_row_col {t:ℕ}(f:S.Cell→Fin t):
    (∀x y,RawShape.cellLE x y→f y≤ f x)↔S.RowDec f∧S.ColDec f:=by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro x y hr hc
      exact h x y ((S.cellLE_iff x y).mpr (by omega))
    · intro x y hc hr
      exact h x y ⟨hr,hc.le⟩
  · rintro ⟨hrow,hcol⟩ x y hxy
    obtain ⟨z,hzr,hzc,hzrel⟩:=S.corner x y hxy
    exact (hcol z y hzc (hzr ▸ hxy.1)).trans (hrow x z hzr.symm hzrel)

def RawShape.AdjacentDec {t:ℕ}(f:S.Cell→Fin t):Prop :=
  (∀ x y,RawShape.row x=RawShape.row y→RawShape.relcol y=RawShape.relcol x+1→f y≤f x) ∧
  (∀ x y,RawShape.col x=RawShape.col y→RawShape.row y=RawShape.row x+1→f y≤f x)

theorem RawShape.row_col_iff_adjacent {t:ℕ}(f:S.Cell→Fin t):
    S.RowDec f∧S.ColDec f↔S.AdjacentDec f:=by
  constructor
  · rintro ⟨hr,hc⟩
    exact ⟨fun x y h1 h2=>hr x y h1 (by omega),fun x y h1 h2=>hc x y h1 (by omega)⟩
  · rintro ⟨hr,hc⟩
    constructor
    · intro x
      have hstep : ∀ k:ℕ,∀ y:S.Cell,RawShape.relcol y=k→RawShape.row x=RawShape.row y→
          RawShape.relcol x≤k→f y≤f x := by
        intro k
        induction k with
        | zero =>
          intro y hk hrow hle
          have he:RawShape.relcol x=RawShape.relcol y:=by omega
          rw [S.cell_ext x y hrow he]
        | succ k ih =>
          intro y hk hrow hle
          by_cases he:RawShape.relcol x=RawShape.relcol y
          · rw [S.cell_ext x y hrow he]
          · let j:=RawShape.row y
            have hm:S.M j<k:=by
              have h:S.M (RawShape.row x)<RawShape.relcol x:=x.2.property
              dsimp [j];rw [hrow] at h;omega
            have hL:k≤S.L j:=by have h:=S.relcol_le y;dsimp [j];omega
            let z:=S.mkCell j k y.1.isLt hm hL
            have hzr:RawShape.row z=RawShape.row y:=rfl
            have hzb:RawShape.relcol z=k:=rfl
            exact (hr z y hzr (by omega)).trans (ih z hzb (hrow.trans hzr.symm) (by omega))
      intro y hrow hle
      exact hstep (RawShape.relcol y) y rfl hrow hle
    · intro x
      have hstep : ∀ k:ℕ,∀ y:S.Cell,RawShape.row y=k→RawShape.col x=RawShape.col y→
          RawShape.row x≤k→f y≤f x := by
        intro k
        induction k with
        | zero =>
          intro y hk hcol hle
          have hrow:RawShape.row x=RawShape.row y:=by omega
          have hb:RawShape.relcol x=RawShape.relcol y:=by
            have hx:=S.relcol_pos x;have hy:=S.relcol_pos y
            unfold RawShape.col at hcol
            omega
          rw [S.cell_ext x y hrow hb]
        | succ k ih =>
          intro y hk hcol hle
          by_cases he:RawShape.row x=RawShape.row y
          · have hb:RawShape.relcol x=RawShape.relcol y:=by
              have hx:=S.relcol_pos x;have hy:=S.relcol_pos y
              unfold RawShape.col at hcol
              omega
            rw [S.cell_ext x y he hb]
          · have hkN:k<S.n:=by have h:=y.1.isLt;change RawShape.row y<S.n at h;omega
            have hL:RawShape.relcol y+1≤S.L k:=by
              have h:=S.outer_strict k (RawShape.row y) (by omega) y.1.isLt
              have hh:=S.relcol_le y
              omega
            have hm:S.M k<RawShape.relcol y+1:=by
              by_cases hkR:k<S.r
              · have hh:=S.inner_endpoint_mono (RawShape.row x) k (by omega) hkR
                have hx:S.M (RawShape.row x)<RawShape.relcol x:=x.2.property
                have hxp:=S.relcol_pos x;have hyp:=S.relcol_pos y
                unfold RawShape.col at hcol
                omega
              · rw [S.inner_zero _ (by omega)];omega
            let z:=S.mkCell k (RawShape.relcol y+1) hkN hm hL
            have hzr:RawShape.row z=k:=rfl
            have hzb:RawShape.relcol z=RawShape.relcol y+1:=rfl
            have hzc:RawShape.col z=RawShape.col y:=by
              unfold RawShape.col
              omega
            exact (hc z y hzc (by omega)).trans (ih z hzr (hcol.trans hzc.symm) (by omega))
      intro y hcol hle
      exact hstep (RawShape.row y) y rfl hcol hle

def RawShape.ShiftedPlanePartitions (t:ℕ):=
  {f:S.Cell→Fin t//S.RowDec f∧S.ColDec f}

/-- Weakly decreasing shifted plane partitions with entries 0,...,t-1 have the
same count as the coordinatewise weakly increasing order maps, via Fin.rev. -/
def RawShape.fillingEquiv (t:ℕ):S.OrderMaps t≃S.ShiftedPlanePartitions t where
  toFun f:=⟨fun x=> (f.val x).rev,(S.dec_iff_row_col _).mp (fun x y h=>Fin.rev_le_rev.mpr (f.property x y h))⟩
  invFun f:=⟨fun x=>(f.val x).rev,fun x y h=>Fin.rev_le_rev.mpr ((S.dec_iff_row_col _).mpr f.property x y h)⟩
  left_inv f:=by apply Subtype.ext;funext x;exact Fin.rev_rev _
  right_inv f:=by apply Subtype.ext;funext x;exact Fin.rev_rev _

theorem RawShape.orderCount_eq_shiftedPlanePartitions (t:ℕ):
    S.orderCount t=Nat.card (S.ShiftedPlanePartitions t):=
  Nat.card_congr (S.fillingEquiv t)

#print axioms RawShape.orderCount_eq_shiftedPlanePartitions
end
end FMPShifted
