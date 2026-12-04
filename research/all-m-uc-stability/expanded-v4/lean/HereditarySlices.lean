import HereditaryColex
import HereditaryShift

/-! Actual one- and two-coordinate sections and the local deficit payments.
Source-only draft, not a kernel receipt. -/
namespace UCSizeStability.Hered
open Finset EcclesDimensionFree EcclesDimensionFree.Elem
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

def deficit (D : Family α) : ℕ := W D.card-weight D

theorem degree_eq_upper (D : Family α) (i : α) :
    degree D i=(D.memberSubfamily i).card := by
  classical
  let V := D.filter (fun A=>i∈A)
  have hin : Set.InjOn (fun A : Finset α=> A.erase i) (↑V : Set (Finset α)) := by
    intro A hA B hB he
    have ha := (mem_filter.mp hA).2
    have hb := (mem_filter.mp hB).2
    simpa only [Finset.insert_erase ha,Finset.insert_erase hb] using congrArg (insert i) he
  exact (card_image_of_injOn hin).symm

theorem nested_upper {D : Family α} (hD : IsLower D) (i : α) :
    D.memberSubfamily i⊆D.nonMemberSubfamily i := by
  intro A hA
  obtain ⟨ha,hn⟩ := mem_memberSubfamily.mp hA
  exact mem_nonMemberSubfamily.mpr ⟨hD _ ha _ (subset_insert _ _),hn⟩

theorem lower_zero {D : Family α} (hD : IsLower D) (i : α) :
    IsLower (D.nonMemberSubfamily i) := by
  intro A hA X hx
  obtain ⟨ha,hn⟩ := mem_nonMemberSubfamily.mp hA
  exact mem_nonMemberSubfamily.mpr ⟨hD _ ha _ hx,fun h=>hn (hx h)⟩

theorem lower_one {D : Family α} (hD : IsLower D) (i : α) :
    IsLower (D.memberSubfamily i) := by
  intro A hA X hx
  obtain ⟨ha,hn⟩ := mem_memberSubfamily.mp hA
  exact mem_memberSubfamily.mpr ⟨hD _ ha _ (insert_subset_insert i hx),fun h=>hn (hx h)⟩

theorem degree_slices (D : Family α) {i j:α} (hij : j≠i) :
    degree D j=degree (D.nonMemberSubfamily i) j+degree (D.memberSubfamily i) j := by
  classical
  have h := sum_slices D i (fun A=>if j∈A then (1:ℕ) else 0)
  simpa only [mem_insert, hij, false_or, ←card_filter, degree] using h

section
variable [Fintype α]

theorem weight_add_deficit {D: Family α} (hD:IsLower D) :
    weight D+deficit D=W D.card := by
  have he := weight_le_colex_of_lower hD
  rw [←W_eq_colex] at he
  unfold deficit
  omega

theorem deficit_slices {D : Family α} (hD : IsLower D) (i:α) :
    deficit D=deficit (D.nonMemberSubfamily i)+deficit (D.memberSubfamily i)+
      (W D.card-(W (D.nonMemberSubfamily i).card+W (D.memberSubfamily i).card+degree D i)) := by
  let L:=D.nonMemberSubfamily i
  let U:=D.memberSubfamily i
  have hl := weight_add_deficit (lower_zero hD i)
  have hu := weight_add_deficit (lower_one hD i)
  have hp := weight_add_deficit hD
  have hw := slices_weight D i
  have hc := slices_card D i
  have hh := colex_super L.card U.card
  have hn := card_le_card (nested_upper hD i)
  rw [min_eq_right hn, hc] at hh
  rw [degree_eq_upper]
  change deficit D=deficit L+deficit U+(W D.card-(W L.card+W U.card+U.card))
  change weight L+deficit L=W L.card at hl
  change weight U+deficit U=W U.card at hu
  change weight D=weight L+weight U+U.card at hw
  change W L.card + W U.card + U.card ≤ W D.card at hh
  omega

theorem one_restriction {D : Family α} (hD : IsLower D) (i : α) (k c : ℕ)
    (hcard : D.card=2^k+c) (hc:c≤2^k) (hi:2*degree D i≤c) :
    deficit (D.nonMemberSubfamily i)+degree D i≤deficit D := by
  have hb:=one_bootstrap k c (degree D i) hc hi
  have hs:=slices_card D i
  have he:=deficit_slices hD i
  have hd:=degree_eq_upper D i
  have ha : 2^k+c-degree D i=(D.nonMemberSubfamily i).card := by omega
  rw [ha,←hcard,hd] at hb
  omega

/-- At most one pivot between sections means their exact colex split has zero
penalty; no approximate parity reduction is used. -/
theorem adjacent_deficit {D:Family α} (hD:IsLower D) (i:α)
    (hadj : (D.nonMemberSubfamily i).card≤(D.memberSubfamily i).card+1) :
    deficit D=deficit (D.nonMemberSubfamily i)+deficit (D.memberSubfamily i) := by
  let a:=(D.nonMemberSubfamily i).card
  let b:=(D.memberSubfamily i).card
  have hb : b≤a := card_le_card (nested_upper hD i)
  have hs : a+b=D.card:=slices_card D i
  have hΔ:=deficit_slices hD i
  rw [degree_eq_upper] at hΔ
  change deficit D=deficit (D.nonMemberSubfamily i)+deficit (D.memberSubfamily i)+
      (W D.card-(W a+W b+b)) at hΔ
  change a≤b+1 at hadj
  have hzero : W D.card=W a+W b+b := by
    rcases (show a=b ∨ a=b+1 by omega) with he|he
    · rw [show D.card=2*b by omega, W_double,he]
      omega
    · rw [show D.card=2*b+1 by omega,W_odd,he]
      omega
  omega

/-- Raw four-section colex budget. b is the i-only count, d the j-only
count, e the overlap; a is the saved double-absent section. -/
theorem two_budget (k c a b d e : ℕ) (hc:c≤2^k)
    (hm:a+b+d+e=2^k+c) (he:e≤b) (hbd:b≤d)
    (hlow:16*(d+e)≤2^k+c) (htwo:c≤2*(b+e)) :
    4*(W a+W b+W d+W e+(b+d+2*e))+(b+d+e)≤4*W (2^k+c) := by
  let h:=b+d+e
  have h4 : 4*h≤2^k := by dsimp [h]; omega
  have hg:=two_scalar k c h hc h4
  have h1:=colex_super b d
  have h2:=colex_super (b+d) e
  rw [min_eq_left hbd] at h1
  rw [min_eq_right (show e≤b+d by omega)] at h2
  have ha : 2^k+c-h=a := by dsimp [h]; omega
  rw [ha] at hg
  change W (b+d)+W e+e≤W h at h2
  change 4*(W a+W b+W d+W e+(b+d+2*e))+h≤4*W (2^k+c)
  have hcc : c≤4*b := by omega
  have hsum : b+d+e=h := rfl
  omega

theorem two_restriction {D : Family α} (hD:IsLower D) {i j : α} (hij:j≠i)
    (k c : ℕ) (hcard:D.card=2^k+c) (hc:c≤2^k)
    (hord : degree D i≤degree D j) (hrare : 16*degree D j≤D.card)
    (hcarry : c≤2*degree D i) :
    4*deficit ((D.nonMemberSubfamily i).nonMemberSubfamily j)+
        (D.card-((D.nonMemberSubfamily i).nonMemberSubfamily j).card)≤4*deficit D := by
  let L:=D.nonMemberSubfamily i
  let U:=D.memberSubfamily i
  let A:=L.nonMemberSubfamily j
  let B:=U.nonMemberSubfamily j
  let V:=L.memberSubfamily j
  let Z:=U.memberSubfamily j
  have hA:=lower_zero (lower_zero hD i) j
  have hB:=lower_zero (lower_one hD i) j
  have hV:=lower_one (lower_zero hD i) j
  have hZ:=lower_one (lower_one hD i) j
  have hX:=slices_card D i
  have hL:=slices_card L j
  have hU:=slices_card U j
  change L.card+U.card=D.card at hX
  change A.card+V.card=L.card at hL
  change B.card+Z.card=U.card at hU
  have hi : degree D i=U.card := degree_eq_upper D i
  have hj := degree_slices D hij
  change degree D j=degree L j+degree U j at hj
  rw [degree_eq_upper L j,degree_eq_upper U j] at hj
  change degree D j=V.card+Z.card at hj
  have hZB : Z.card≤B.card := card_le_card (nested_upper (lower_one hD i) j)
  have hh:=two_budget k c A.card B.card V.card Z.card hc (by omega) hZB (by omega)
    (by omega) (by omega)
  rw [←hcard] at hh
  have w:=slices_weight D i
  have wl:=slices_weight L j
  have wu:=slices_weight U j
  change weight D=weight L+weight U+U.card at w
  change weight L=weight A+weight V+V.card at wl
  change weight U=weight B+weight Z+Z.card at wu
  have ha : weight A+deficit A=W A.card := weight_add_deficit hA
  have hb : weight B+deficit B=W B.card := weight_add_deficit hB
  have hv : weight V+deficit V=W V.card := weight_add_deficit hV
  have hz : weight Z+deficit Z=W Z.card := weight_add_deficit hZ
  have hp:=weight_add_deficit hD
  change 4*deficit A+(D.card-A.card)≤4*deficit D
  omega

end
#print axioms one_restriction
#print axioms two_restriction
end UCSizeStability.Hered
