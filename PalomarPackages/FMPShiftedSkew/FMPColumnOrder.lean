module
public import FMPPathColumns
public import FMPEndpointOrder
@[expose] public section
namespace FMPShifted
noncomputable section
open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

def colIndex (P Q:Point) (x:ℕ) (hx:P.1≤x∧x≤Q.1):Fin (Q.1-P.1+1):=
  ⟨x-P.1,by omega⟩

abbrev absLo (P Q:Point) (H:NEPath P Q) (x:ℕ) (hx:P.1≤x∧x≤Q.1) :=
  colLo P Q H (colIndex P Q x hx)
abbrev absHi (P Q:Point) (H:NEPath P Q) (x:ℕ) (hx:P.1≤x∧x≤Q.1) :=
  colHi P Q H (colIndex P Q x hx)

theorem path_abs_column_iff (P Q:Point) (H:NEPath P Q) (x y:ℕ)
    (hx:P.1≤x∧x≤Q.1):
    (within P Q (x+y)∧pathX P H.val (x+y)=x) ↔
      absLo P Q H x hx≤y∧y≤absHi P Q H x hx := by
  have h:=path_column_iff P Q H (colIndex P Q x hx) y
  have he:P.1+(colIndex P Q x hx).val=x:=by unfold colIndex;dsimp;omega
  rw [he] at h
  exact h

theorem path_pair_column_order (P Q U V:Point) (H:NEPath P Q) (K:NEPath U V)
    (hsrcx:U.1≤P.1) (hsrcy:P.2<U.2)
    (hno:∀t,within P Q t→within U V t→pathX P H.val t≠pathX U K.val t)
    (x:ℕ) (hP:P.1≤x∧x≤Q.1) (hU:U.1≤x∧x≤V.1):
    absHi P Q H x hP<absLo U V K x hU := by
  by_contra hnot
  let lP:=absLo P Q H x hP
  let uP:=absHi P Q H x hP
  let lU:=absLo U V K x hU
  let uU:=absHi U V K x hU
  have hLP:lP≤uP:=colLo_le_colHi _ _ _ _
  have hLU:lU≤uU:=colLo_le_colHi _ _ _ _
  have hnot':lU≤uP:=by change ¬uP<lU at hnot;omega
  have hrev:uU<lP:=by
    by_contra hn
    let y:=max lP lU
    have hp':lP≤y∧y≤uP:=⟨le_max_left _ _,max_le hLP hnot'⟩
    have hu':lU≤y∧y≤uU:=⟨le_max_right _ _,max_le (by omega) hLU⟩
    have hp:=(path_abs_column_iff P Q H x y hP).mpr hp'
    have hu:=(path_abs_column_iff U V K x y hU).mpr hu'
    exact hno (x+y) hp.1 hu.1 (hp.2.trans hu.2.symm)
  let t:=x+uU
  let a:=max (level P) (level U)
  have hK:within U V t∧pathX U K.val t=x:=
    (path_abs_column_iff U V K x uU hU).mpr ⟨hLU,le_rfl⟩
  have hH:within P Q (x+lP)∧pathX P H.val (x+lP)=x:=
    (path_abs_column_iff P Q H x lP hP).mpr ⟨le_rfl,hLP⟩
  have htilt:t<x+lP:=by dsimp [t];omega
  have hUlow:U.2≤uU:=(colHi_bounds U V K _).1
  have hPt:within P Q t:=by
    have hHP:=hH.1.2
    unfold within level at *
    dsimp [t] at *
    omega
  have hat:a≤t:=max_le hPt.1 hK.1.1
  have haP:within P Q a:=⟨le_max_left _ _,hat.trans hPt.2⟩
  have haU:within U V a:=⟨le_max_right _ _,hat.trans hK.1.2⟩
  have hstart:pathX U K.val a≤pathX P H.val a:=by
    by_cases hh:level P≤level U
    · have ha:a=level U:=max_eq_right hh
      have hPlo: P.1≤pathX P H.val a:=(pathX_bounds _ _ _ _ haP).1
      rw [ha] at hPlo
      rw [ha,pathX_start U V K]
      exact hsrcx.trans hPlo
    · have ha:a=level P:=max_eq_left (by omega)
      have hy:U.2≤pathY U K.val a:=(pathY_bounds U V K a haU).1
      have hx:=pathX_le_level U V K a haU
      unfold pathY at hy
      rw [ha] at hy hx
      rw [ha,pathX_start P Q H]
      have hl:level P=P.1+P.2:=rfl
      omega
  have hend:pathX P H.val t<pathX U K.val t:=by
    rw [hK.2]
    have hle:pathX P H.val t≤x:=by
      have h:=pathX_mono P H.val htilt.le
      rwa [hH.2] at h
    by_contra hn
    have he:pathX P H.val t=x:=by omega
    have hc:=(path_abs_column_iff P Q H x uU hP).mp ⟨hPt,he⟩
    change lP≤uU∧uU≤uP at hc
    omega
  obtain ⟨s,hs,hs',he⟩:=discrete_crossing (pathX P H.val) (pathX U K.val) a t hat
    (pathX_mono _ _) (pathX_step_le _ _) hstart hend
  exact hno s ⟨haP.1.trans hs,hs'.trans hPt.2⟩ ⟨haU.1.trans hs,hs'.trans hK.1.2⟩ he

/-- A strict vertical gap in each common column guarantees no collision. -/
theorem path_pair_gap_disjoint (P Q U V:Point) (H:NEPath P Q) (K:NEPath U V)
    (hgap:∀x (hP:P.1≤x∧x≤Q.1) (hU:U.1≤x∧x≤V.1),absHi P Q H x hP<absLo U V K x hU):
    ∀t,within P Q t→within U V t→pathX P H.val t≠pathX U K.val t := by
  intro t ht hu he
  let x:=pathX P H.val t
  let y:=t-x
  have hp:=pathX_bounds P Q H t ht
  have hk:=pathX_bounds U V K t hu
  rw [←he] at hk
  have hle:x≤t:=pathX_le_level P Q H t ht
  have hxy:x+y=t:=Nat.add_sub_of_le hle
  have hP:within P Q (x+y)∧pathX P H.val (x+y)=x:=by rw [hxy];exact ⟨ht,rfl⟩
  have hU:within U V (x+y)∧pathX U K.val (x+y)=x:=by rw [hxy];exact ⟨hu,he.symm⟩
  have h1:=(path_abs_column_iff P Q H x y hp).mp hP
  have h2:=(path_abs_column_iff U V K x y hk).mp hU
  have h3:=hgap x hp hk
  omega

#print axioms path_pair_column_order
end
end FMPShifted
