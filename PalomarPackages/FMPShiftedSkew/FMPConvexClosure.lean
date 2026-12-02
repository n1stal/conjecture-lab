module
public import FMPConvexShape
public import FMPPosetPolynomial
@[expose] public section
namespace FMPShifted
open Finset Polynomial FMPCoproduct
noncomputable section
set_option maxHeartbeats 1000000
variable (S:Shape)

theorem convex_closed : Closed (@Shape.cellLE S) (ConvexCells S) :=by
  intro U I hU hI
  constructor
  · intro x hx y hy z hxz hzy
    exact hI.2 z (hU x (hI.1 hx) y (hI.1 hy) z hxz hzy) y hy hzy
  · intro x hx y hy z hxz hzy
    have hx':=mem_sdiff.mp hx
    have hy':=mem_sdiff.mp hy
    have hz:=hU x hx'.1 y hy'.1 z hxz hzy
    exact mem_sdiff.mpr ⟨hz,fun h=>hx'.2 (hI.2 x hx'.1 z h hxz)⟩

def rowsLeft (U:Finset S.Cell) (i:ℕ) := U.filter (fun x=>Shape.row x≤ i)
def rowsRight (U:Finset S.Cell) (i:ℕ) := U.filter (fun x=>i< Shape.row x)

theorem rowsLeft_convex {U:Finset S.Cell}(hU:ConvexCells S U)(i:ℕ):
    ConvexCells S (rowsLeft S U i):=by
  intro x hx y hy z hxz hzy
  have hx':=mem_filter.mp hx
  have hy':=mem_filter.mp hy
  exact mem_filter.mpr ⟨hU x hx'.1 y hy'.1 z hxz hzy,hzy.1.trans hy'.2⟩

theorem rowsRight_convex {U:Finset S.Cell}(hU:ConvexCells S U)(i:ℕ):
    ConvexCells S (rowsRight S U i):=by
  intro x hx y hy z hxz hzy
  have hx':=mem_filter.mp hx
  have hy':=mem_filter.mp hy
  exact mem_filter.mpr ⟨hU x hx'.1 y hy'.1 z hxz hzy,hx'.2.trans_le hxz.1⟩

theorem noLink_cross {U:Finset S.Cell}(hU:ConvexCells S U)(i:ℕ)
    (hno:¬AdjacentLink S U i) (x:↥(rowsLeft S U i))(y:↥(rowsRight S U i)):
    ¬Shape.cellLE x.val y.val ∧ ¬Shape.cellLE y.val x.val:=by
  have hx:=mem_filter.mp x.property
  have hy:=mem_filter.mp y.property
  refine ⟨?_,?_⟩
  · intro hxy
    exact hno (crossing_adjacent S hU x.val y.val hx.1 hy.1 hxy i hx.2 (by omega))
  · intro hyx
    have h:=hyx.1
    omega

def splitRowsEquiv (U:Finset S.Cell)(i:ℕ)(hU:ConvexCells S U)
    (hno:¬AdjacentLink S U i)(t:ℕ):
    Maps (@Shape.cellLE S) U t ≃
      Maps (@Shape.cellLE S) (rowsLeft S U i) t × Maps (@Shape.cellLE S) (rowsRight S U i) t where
  toFun f:=⟨⟨fun x=>f.val ⟨x.val,(mem_filter.mp x.property).1⟩,fun _ _ h=>f.property _ _ h⟩,
    ⟨fun x=>f.val ⟨x.val,(mem_filter.mp x.property).1⟩,fun _ _ h=>f.property _ _ h⟩⟩
  invFun p:=by
    refine ⟨fun x=>if hx:Shape.row x.val≤ i then p.1.val ⟨x.val,mem_filter.mpr ⟨x.property,hx⟩⟩
      else p.2.val ⟨x.val,mem_filter.mpr ⟨x.property,by omega⟩⟩,?_⟩
    intro x y hxy
    by_cases hx:Shape.row x.val≤ i <;> by_cases hy:Shape.row y.val≤ i
    · simp only [dite_eq_left hx,dite_eq_left hy]
      exact p.1.property _ _ hxy
    · exact ((noLink_cross S hU i hno ⟨x.val,mem_filter.mpr ⟨x.property,hx⟩⟩
        ⟨y.val,mem_filter.mpr ⟨y.property,by omega⟩⟩).1 hxy).elim
    · exact ((noLink_cross S hU i hno ⟨y.val,mem_filter.mpr ⟨y.property,hy⟩⟩
        ⟨x.val,mem_filter.mpr ⟨x.property,by omega⟩⟩).2 hxy).elim
    · simp only [dite_eq_right hx,dite_eq_right hy]
      exact p.2.property _ _ hxy
  left_inv f:=by
    apply Subtype.ext
    funext x
    by_cases hx:Shape.row x.val≤ i
    · simp [hx]
    · simp [hx]
  right_inv p:=by
    apply Prod.ext
    · apply Subtype.ext
      funext x
      have hx:Shape.row x.val≤ i:=(mem_filter.mp x.property).2
      simp [hx]
    · apply Subtype.ext
      funext x
      have hx:¬Shape.row x.val≤ i:=not_le.mpr (mem_filter.mp x.property).2
      simp [hx]

theorem rows_poly_mul (U:Finset S.Cell)(i:ℕ)(hU:ConvexCells S U)
    (hno:¬AdjacentLink S U i):
    omegaPoly (@Shape.cellLE S) U =
      omegaPoly (@Shape.cellLE S) (rowsLeft S U i)*omegaPoly (@Shape.cellLE S) (rowsRight S U i):=by
  apply FMPAlgebra.eval_nat_ext
  intro t
  rw [eval_mul,omegaPoly_eval,omegaPoly_eval,omegaPoly_eval]
  have h:=Nat.card_congr (splitRowsEquiv S U i hU hno t)
  rw [Nat.card_prod] at h
  exact_mod_cast h

def equivMaps {U:Finset S.Cell} (T:Shape)(e:↥U≃T.Cell)
    (he:∀ x y:↥U,Shape.cellLE x.val y.val↔Shape.cellLE (e x) (e y))(t:ℕ):
    Maps (@Shape.cellLE S) U t≃T.OrderMaps t where
  toFun f:=⟨fun x=>f.val (e.symm x),by
    intro x y hxy
    apply f.property
    apply (he _ _).mpr
    simpa using hxy⟩
  invFun f:=⟨fun x=>f.val (e x),fun x y h=>f.property _ _ ((he _ _).mp h)⟩
  left_inv f:=by apply Subtype.ext;funext x;simp
  right_inv f:=by apply Subtype.ext;funext x;simp

theorem block_isPoly (U:Finset S.Cell)(a b:ℕ)(hU:ConvexCells S U)(h:RowBlock S U a b):
    (blockShape S U a b hU h).IsOrderPolynomial (omegaPoly (@Shape.cellLE S) U) :=by
  intro t
  rw [omegaPoly_eval]
  exact_mod_cast Nat.card_congr (equivMaps S _ (blockEquiv S U a b hU h)
    (blockEquiv_rel S U a b hU h) t)

theorem convex_linear (hlin:∀ T:Shape,T.Connected→0< T.n→∀ P:ℚ[X],
        T.IsOrderPolynomial P→0≤ P.coeff 1):
    ∀ U:Finset S.Cell,ConvexCells S U→0≤(omegaPoly (@Shape.cellLE S) U).coeff 1:=by
  intro U hU
  by_cases hne:U.Nonempty
  · let R:=U.image Shape.row
    have hR:R.Nonempty:=hne.image _
    let a:=R.min' hR
    let b:=R.max' hR
    have ha:a∈R:=min'_mem _ _
    have hb:b∈R:=max'_mem _ _
    obtain ⟨x,hx,hxr⟩:=mem_image.mp ha
    obtain ⟨y,hy,hyr⟩:=mem_image.mp hb
    have hab:a≤ b:=min'_le _ _ hb
    have hbnd:∀ z∈U,a≤ Shape.row z∧Shape.row z≤ b:=by
      intro z hz
      have hr:Shape.row z∈R:=mem_image.mpr ⟨z,hz,rfl⟩
      exact ⟨min'_le _ _ hr,le_max' _ _ hr⟩
    by_cases hl:∀ i,a≤ i→i< b→AdjacentLink S U i
    · have hall:∀ i,a≤ i→i≤ b→(rowCols S U i).Nonempty:=by
        intro i hai hib
        by_cases hlt:i< b
        · obtain ⟨z,hz,w,hw,hzr,hwr,hzw⟩:=hl i hai hlt
          exact ⟨Shape.col z,(mem_rowCols S).mpr ⟨z,hz,hzr,rfl⟩⟩
        · have he:i=b:=by omega
          exact ⟨Shape.col y,(mem_rowCols S).mpr ⟨y,hy,by omega,rfl⟩⟩
      let h:RowBlock S U a b:=⟨hab,hbnd,hall,hl⟩
      exact hlin (blockShape S U a b hU h) (blockShape_connected S U a b hU h) (by change 0< blockN a b;unfold blockN;omega)
        _ (block_isPoly S U a b hU h)
    · push Not at hl
      obtain ⟨i,hai,hib,hno⟩:=hl
      have hLn:(rowsLeft S U i).Nonempty:=⟨x,mem_filter.mpr ⟨hx,by omega⟩⟩
      have hRn:(rowsRight S U i).Nonempty:=⟨y,mem_filter.mpr ⟨hy,by omega⟩⟩
      rw [rows_poly_mul S U i hU hno,Polynomial.mul_coeff_one,omegaPoly_const _ hLn,omegaPoly_const _ hRn]
      simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne,omegaPoly_empty]
    norm_num [Polynomial.coeff_one]

theorem orderPoly_all_nonnegative_of_connected
    (hlin:∀ T:Shape,T.Connected→0< T.n→∀ P:ℚ[X],T.IsOrderPolynomial P→0≤ P.coeff 1)
    {P:ℚ[X]} (hP:S.IsOrderPolynomial P) (j:ℕ):0≤ P.coeff j:=by
  classical
  let : Fintype S.Cell := Fintype.ofFinite _
  have hp:P=omegaPoly (@Shape.cellLE S) (univ:Finset S.Cell):=by
    apply FMPAlgebra.eval_nat_ext
    intro t
    rw [hP,omegaPoly_eval]
    exact_mod_cast (Nat.card_congr (equivMaps S S
      (Equiv.subtypeUnivEquiv fun _=>mem_univ _) (by intro x y;rfl) t)).symm
  rw [hp]
  exact nonnegative_of_linear (@Shape.cellLE S) (convex_closed S) (convex_linear S hlin) _ (by intro x hx y hy z hxz hzy;exact mem_univ _) j

#print axioms orderPoly_all_nonnegative_of_connected
end
end FMPShifted
