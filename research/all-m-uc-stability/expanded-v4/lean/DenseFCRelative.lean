import DenseFCFinal
import Mathlib.Combinatorics.SetFamily.HarrisKleitman

/-! New source-only sharpening: a single global Reimer rising map preserves
the upper ideal's actual membership, and ambient Harris bounds the total
interval volume. This is a relative integer version of the localized-average
method, not an unrestricted Frankl proof. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace UCSizeStability.DenseFC
open Finset FalgasRavry Hered
open EcclesDimensionFree (weight IsLower)
open EcclesDimensionFree.Elem (W)
open scoped BigOperators
noncomputable section
variable {α:Type*}[DecidableEq α][Fintype α]

def upperHullOn (J:Finset α) (H:Family α) : Family α := by
  classical
  exact J.powerset.filter (fun X=>∃A∈H,A⊆X)

def upperIn (G H:Family α) : Prop :=
  H⊆G ∧ ∀ A∈H,∀ B∈G,A⊆B→B∈H

def relativeImage (G H:Family α) (J:Finset α) : Family α :=
  H.image (tracked G J.toList)

theorem hull_upper (J:Finset α) (H:Family α) : UpperOn J (upperHullOn J H) := by
  classical
  refine ⟨?_,?_⟩
  · intro X hX
    exact Finset.mem_powerset.mp (Finset.mem_filter.mp hX).1
  · intro X hX Y hXY hY
    obtain ⟨A,hA,hAX⟩:=(Finset.mem_filter.mp hX).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hY,⟨A,hA,hAX.trans hXY⟩⟩

theorem relative_image_eq {G H:Family α} {J:Finset α}
    (hG:UnionClosed G)(hs:support G J)(hH:upperIn G H) :
    relativeImage G H J=imageAt G J.toList∩upperHullOn J H := by
  classical
  ext X
  constructor
  · intro hX
    obtain ⟨A,hA,rfl⟩:=Finset.mem_image.mp hX
    have hS:=tracked_on hs J.toList (fun i hi=>by simpa using hi) (hH.1 hA)
    exact Finset.mem_inter.mpr ⟨original_into _ (hH.1 hA),
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS,⟨A,hA,tracked_extends G _ A⟩⟩⟩
  · intro hX
    obtain ⟨hU,hE⟩:=Finset.mem_inter.mp hX
    obtain ⟨B,hB,rfl⟩:=Finset.mem_image.mp hU
    obtain ⟨A,hA,hAX⟩:=(Finset.mem_filter.mp hE).2
    have hAB:=tracked_reflects hG hB (hH.1 hA) J.toList hAX
    exact Finset.mem_image.mpr ⟨B,hH.2 A hA B hB hAB,rfl⟩

theorem upper_inter {J:Finset α}{U E:Family α}(hu:UpperOn J U)(he:UpperOn J E):
    UpperOn J (U∩E) := by
  refine ⟨?_,?_⟩
  · intro A hA
    exact hu.1 A (Finset.mem_inter.mp hA).1
  · intro A hA B hAB hBJ
    obtain ⟨hAu,hAe⟩:=Finset.mem_inter.mp hA
    exact Finset.mem_inter.mpr ⟨hu.2 _ hAu _ hAB hBJ,he.2 _ hAe _ hAB hBJ⟩

theorem relative_image_card {G H:Family α}{J:Finset α}
    (hG:UnionClosed G)(hH:H⊆G) :
    (relativeImage G H J).card=H.card :=
  Finset.card_image_of_injOn (fun _ ha _ hb he=>tracked_injOn hG _ (hH ha) (hH hb) he)

theorem reflected_inter {J:Finset α}{U E:Family α}(hu:support U J)(he:support E J):
    reflected J (U∩E)=reflected J U∩reflected J E := by
  classical
  ext X
  constructor
  · intro hX
    obtain ⟨A,hA,rfl⟩:=Finset.mem_image.mp hX
    obtain ⟨ha,hb⟩:=Finset.mem_inter.mp hA
    exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨A,ha,rfl⟩,
      Finset.mem_image.mpr ⟨A,hb,rfl⟩⟩
  · intro hX
    obtain ⟨huX,heX⟩:=Finset.mem_inter.mp hX
    obtain ⟨A,hA,ha⟩:=Finset.mem_image.mp huX
    obtain ⟨B,hB,hb⟩:=Finset.mem_image.mp heX
    have hab : J\A=J\B:=ha.trans hb.symm
    have hh:=congrArg (fun Y:Finset α=>J\Y) hab
    rw [reflect_twice (hu A hA),reflect_twice (he B hB)] at hh
    subst B
    exact Finset.mem_image.mpr ⟨A,Finset.mem_inter.mpr ⟨hA,hB⟩,ha⟩

/-- Actual Harris on a marked relative cube: use bitwise reflection and the
pinned finite lower-set theorem, not the ambient ground size. -/
theorem relative_harris {J:Finset α}{U E:Family α}(hu:UpperOn J U)(he:UpperOn J E):
    U.card*E.card≤2^J.card*(U∩E).card := by
  have huL:IsLowerSet (↑(reflected J U):Set (Finset α)) := by
    intro A X hAX hX
    exact reflected_lower hu A hX X hAX
  have heL:IsLowerSet (↑(reflected J E):Set (Finset α)) := by
    intro A X hAX hX
    exact reflected_lower he A hX X hAX
  have hsU:support (reflected J U) J := by
    intro X hX
    obtain ⟨A,_,rfl⟩:=Finset.mem_image.mp hX
    exact Finset.sdiff_subset
  have hsE:support (reflected J E) J := by
    intro X hX
    obtain ⟨A,_,rfl⟩:=Finset.mem_image.mp hX
    exact Finset.sdiff_subset
  have hh:=huL.le_card_inter_finset' heL hsU hsE
  rw [(reflected_card_weight hu.1).1,(reflected_card_weight he.1).1,
    ←reflected_inter hu.1 he.1,(reflected_card_weight (upper_inter hu he).1).1] at hh
  exact hh

theorem relative_box_volume {G H:Family α}{J:Finset α}
    (hG:UnionClosed G)(hs:support G J)(hH:upperIn G H) :
    (∑A∈H,2^(relativeWidth G J A))≤(upperHullOn J H).card := by
  classical
  let boxes:=fun A:Finset α=>Finset.Icc A (tracked G J.toList A)
  have hdis:(↑H:Set (Finset α)).PairwiseDisjoint boxes := by
    intro A hA B hB hne
    exact intervals_disjoint hG J.toList (hH.1 hA) (hH.1 hB) hne
  have hsub:H.biUnion boxes⊆upperHullOn J H := by
    intro X hX
    obtain ⟨A,hA,hXA⟩:=Finset.mem_biUnion.mp hX
    obtain ⟨hAX,hXt⟩:=Finset.mem_Icc.mp hXA
    have ht:=tracked_on hs J.toList (fun i hi=>by simpa using hi) (hH.1 hA)
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hXt.trans ht),⟨A,hA,hAX⟩⟩
  calc
    _=∑A∈H,(boxes A).card:=by
      apply Finset.sum_congr rfl
      intro A _
      exact (Finset.card_Icc_finset (tracked_extends G J.toList A)).symm
    _=(H.biUnion boxes).card:=(Finset.card_biUnion hdis).symm
    _≤_:=(Finset.card_le_card hsub)

theorem relative_rise_ledger {G H:Family α}{J:Finset α}
    (hG:UnionClosed G)(hs:support G J)(hH:upperIn G H) :
    (G.card*(∑A∈H,2^(relativeWidth G J A))≤2^J.card*H.card) ∧
    J.card*H.card≤weight H+W H.card+(∑A∈H,relativeWidth G J A) := by
  have hu:=relative_up hs
  have he:=hull_upper J H
  have hi:=relative_image_eq hG hs hH
  have hc: (imageAt G J.toList).card=G.card:=
    Finset.card_image_of_injOn (tracked_injOn hG _)
  have hIc:=relative_image_card (J:=J) hG hH.1
  have hHarris:=relative_harris hu he
  rw [hc,←hi,hIc] at hHarris
  refine ⟨(Nat.mul_le_mul_left G.card (relative_box_volume hG hs hH)).trans hHarris,?_⟩
  have hUp:UpperOn J (relativeImage G H J):=hi.symm ▸ upper_inter hu he
  obtain ⟨hRc,hRw⟩:=reflected_card_weight hUp.1
  rw [hIc] at hRc hRw
  have hr:=lower_weight_bound (reflected_lower hUp)
  rw [hRc] at hr
  have hweight : weight (relativeImage G H J)=weight H+∑A∈H,relativeWidth G J A := by
    unfold relativeImage weight
    rw [Finset.sum_image (fun A ha B hb hh=>tracked_injOn hG _ (hH.1 ha) (hH.1 hb) hh),
      ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro A ha
    have h:=Finset.card_le_card (tracked_extends G J.toList A)
    unfold relativeWidth
    omega
  rw [hweight] at hRw
  omega

theorem dense_relative_displacement {G H:Family α}{J:Finset α}
    (hG:UnionClosed G)(hs:support G J)(hH:upperIn G H)
    (hden:2*2^J.card≤3*G.card) :
    2*(∑A∈H,relativeWidth G J A)≤H.card := by
  have hvol: G.card*(∑A∈H,2^(relativeWidth G J A))≤2^J.card*H.card :=
    (relative_rise_ledger hG hs hH).1
  by_cases hm:H.card=0
  · simp [Finset.card_eq_zero.mp hm]
  have ha:0<G.card:=by
    have hh:=Finset.card_le_card hH.1
    omega
  have hp : G.card*(2*(∑A∈H,2^(relativeWidth G J A)))≤G.card*(3*H.card) := by
    calc
      _=2*(G.card*(∑A∈H,2^(relativeWidth G J A))):=by ring
      _≤2*(2^J.card*H.card):=Nat.mul_le_mul_left 2 hvol
      _=(2*2^J.card)*H.card:=by ring
      _≤(3*G.card)*H.card:=Nat.mul_le_mul_right _ hden
      _=_:=by ring
  have hh:=Nat.le_of_mul_le_mul_left hp ha
  have hw : (∑A∈H,(relativeWidth G J A+1))≤∑A∈H,2^(relativeWidth G J A) := by
    apply Finset.sum_le_sum
    intro A _
    have hp:=Nat.two_pow_pos (relativeWidth G J A)
    have hw:=width_ge (relativeWidth G J A)
    omega
  rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at hw
  omega



/-- Piecewise-dyadic linear lower support for the exponential on integer
interval widths; the slope-one endpoint also includes ell=0. -/
theorem width_linear (ell r:ℕ) : 2^ell*(r+1)≤ell*2^ell+2^r := by
  by_cases hz:ell=0
  · subst ell
    have hw:=width_ge r
    have hp:=Nat.two_pow_pos r
    simp only [pow_zero,one_mul,Nat.zero_mul,Nat.zero_add]
    omega
  have he:1≤ell:=by omega
  have hw:=pay_width_row ell r he
  calc
    2^ell*(r+1)=2^ell*r+2^ell:=by ring
    _≤((ell-1)*2^ell+2^r)+2^ell:=Nat.add_le_add_right hw _
    _=((ell-1)+1)*2^ell+2^r:=by ring
    _=ell*2^ell+2^r:=by rw [show ell-1+1=ell by omega]

/-- Exact integer relative Reimer inequality for every dyadic support
index k; choose k=ceil(log₂ |G|) to obtain the optimal discrete linear
version. No logarithms in the actual theorem. -/
theorem relative_weight_dyadic {G H:Family α}{J:Finset α}
    (hG:UnionClosed G)(hs:support G J)(hH:upperIn G H)
    (k:ℕ)(hk:k≤J.card) :
    G.card*((k+1)*H.card)≤G.card*(weight H+W H.card)+2^k*H.card := by
  classical
  let n:=J.card
  let a:=G.card
  let h:=H.card
  let ell:=n-k
  let P:=2^ell
  let gap:=∑A∈H,relativeWidth G J A
  let box:=∑A∈H,2^(relativeWidth G J A)
  obtain ⟨hv,hr⟩:=relative_rise_ledger hG hs hH
  change a*box≤2^n*h at hv
  change n*h≤weight H+W h+gap at hr
  have hn:k+ell=n:=by dsimp [ell];omega
  have hn' : (k+1)+ell=n+1:=by omega
  have hM:2^n=P*2^k:=by rw [←hn,pow_add,Nat.mul_comm]
  have hP:0<P:=Nat.two_pow_pos _
  have hw : P*(gap+h)≤ell*P*h+box := by
    calc
      P*(gap+h)=∑A∈H,P*(relativeWidth G J A+1):=by
        have hsum : (∑ A∈H,P*(relativeWidth G J A+1))=
            (∑ A∈H,P*relativeWidth G J A)+(∑ _A∈H,P) := by
          simp only [Nat.mul_add,Nat.mul_one,Finset.sum_add_distrib]
        rw [hsum,←Finset.mul_sum,Nat.mul_add]
        change P*gap+P*h=P*gap+∑ _A∈H,P
        simp [h,Nat.nsmul_eq_mul,Nat.mul_comm]
      _≤∑A∈H,(ell*P+2^(relativeWidth G J A)):=
        Finset.sum_le_sum (fun A _=>width_linear ell (relativeWidth G J A))
      _=ell*P*h+box:=by simp [Finset.sum_add_distrib,Nat.nsmul_eq_mul,h,box,Nat.mul_comm]
  have hbase:(a*P)*(n*h+h)≤(a*P)*(weight H+W h+gap+h):=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right hr _)
  have hc : P*(a*((k+1)*h)+a*(ell*h))≤
      P*(a*(weight H+W h)+(2^k)*h+a*(ell*h)) := by
    calc
      _=(a*P)*(n*h+h):=by
        rw [←hn]
        ring
      _≤(a*P)*(weight H+W h+gap+h):=hbase
      _=(a*P)*(weight H+W h)+a*(P*(gap+h)):=by ring
      _≤(a*P)*(weight H+W h)+a*(ell*P*h+box):=
        Nat.add_le_add_left (Nat.mul_le_mul_left a hw) _
      _=(a*P)*(weight H+W h)+(a*(ell*P*h)+a*box):=by ring
      _≤(a*P)*(weight H+W h)+(a*(ell*P*h)+2^n*h):=
        Nat.add_le_add_left (Nat.add_le_add_left hv _) _
      _=_:=by rw [hM];ring
  have hh:=Nat.le_of_mul_le_mul_left hc hP
  change a*((k+1)*h)≤a*(weight H+W h)+2^k*h
  omega

#print axioms relative_weight_dyadic

#print axioms relative_rise_ledger
#print axioms dense_relative_displacement
end
end UCSizeStability.DenseFC
