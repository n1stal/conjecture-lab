module
public import TDExcess
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset

@[expose] public section
namespace TotalAnnihilation
open Finset
set_option linter.unusedSectionVars false
variable {V : Type*} [LinearOrder V]

def mass (S:Finset V)(E:Finset (V×V))(A:Finset V):ℕ:=∑v∈A,deg S E v

def Optimal (S:Finset V)(E:Finset (V×V))(A:Finset V):Prop:=
  Annihilates S E A ∧ (∀B,Annihilates S E B→B.card≤A.card) ∧
  (∀B,Annihilates S E B→B.card=A.card→mass S E A≤mass S E B)

theorem optimal_exists (S:Finset V)(E:Finset (V×V)):∃A,Optimal S E A:=by
  classical
  let X:=S.powerset.filter (fun A=>Annihilates S E A)
  have hX:X.Nonempty:=⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp[Annihilates]⟩⟩
  obtain ⟨B,hB,hmax⟩:=exists_max_image X Finset.card hX
  let Y:=X.filter (fun A=>A.card=B.card)
  have hY:Y.Nonempty:=⟨B,by simp[Y,hB]⟩
  obtain ⟨A,hA,hmin⟩:=exists_min_image Y (mass S E) hY
  have hAX:A∈X:=(mem_filter.mp hA).1
  have hcard:A.card=B.card:=(mem_filter.mp hA).2
  refine ⟨A,(mem_filter.mp hAX).2,?_,?_⟩
  · intro C hC
    rw[hcard]
    exact hmax C (mem_filter.mpr ⟨mem_powerset.mpr hC.1,hC⟩)
  · intro C hC hCcard
    apply hmin
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hC.1,hC⟩,hCcard.trans hcard⟩

theorem optimal_order {S:Finset V}{E:Finset (V×V)}{A:Finset V}(h:Optimal S E A)
    {u v:V}(hu:u∈A)(hv:v∈S\A):deg S E u≤deg S E v:=by
  by_contra! hn
  let B:=insert v (A.erase u)
  have hvA:v∉A:=(mem_sdiff.mp hv).2
  have hBcard:B.card=A.card:=by
    unfold B
    rw[card_insert_of_notMem (fun hh=>hvA (mem_of_mem_erase hh)),card_erase_of_mem hu]
    have hp:=card_pos.mpr ⟨u,hu⟩
    omega
  have hbsub:B⊆S:=by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact (mem_sdiff.mp hv).1
    · exact h.1.1 (mem_of_mem_erase hx)
  have hm:mass S E B + deg S E u=mass S E A + deg S E v:=by
    unfold B mass
    rw[sum_insert (fun hh=>hvA (mem_of_mem_erase hh)),←sum_erase_add _ _ hu]
    omega
  have hmass:mass S E A≤E.card:=h.1.2
  have hbann:Annihilates S E B:=⟨hbsub,by change mass S E B≤E.card;omega⟩
  have hi:=h.2.2 B hbann hBcard
  omega

theorem cutoff_exists {S:Finset V}{E:Finset (V×V)}{A:Finset V}
    (hG:GraphValid S E)(hE:E.Nonempty)(h:Optimal S E A):
    ∃v∈S\A,∀w∈S\A,deg S E v≤deg S E w :=by
  have hne:(S\A).Nonempty:=by
    by_contra! hh
    have hEq:S=A:=by
      apply subset_antisymm _ h.1.1
      intro x hx
      by_contra hn
      have hm:x∈S\A:=mem_sdiff.mpr ⟨hx,hn⟩
      rw[hh] at hm
      exact notMem_empty _ hm
    have hd:=degree_sum hG
    have he:=card_pos.mpr hE
    have hA:=h.1.2
    rw[←hEq] at hA
    omega
  exact exists_min_image (S\A) (deg S E) hne

theorem cutoff_slack {S:Finset V}{E:Finset (V×V)}{A:Finset V}
    (h:Optimal S E A){v:V}(hv:v∈S\A):
    E.card<mass S E A+deg S E v:=by
  by_contra! hh
  have hvn:v∉A:=(mem_sdiff.mp hv).2
  have hAnn:Annihilates S E (insert v A):=by
    refine ⟨?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact (mem_sdiff.mp hv).1
      · exact h.1.1 hx
    · rw[sum_insert hvn]
      unfold mass at hh
      omega
  have hC:=h.2.1 _ hAnn
  rw[card_insert_of_notMem hvn] at hC
  omega

theorem excess_at_cutoff {S:Finset V}{E:Finset (V×V)}{A:Finset V}
    (hG:GraphValid S E)(h:Optimal S E A){v:V}(hv:v∈S\A)
    (hmin:∀w∈S\A,deg S E v≤deg S E w):
    (E.card:ℤ)-excess S E (deg S E v)=((deg S E v:ℤ)*((S\A).card))+(mass S E A:ℤ)-E.card:=by
  let d:=deg S E v
  change (E.card:ℤ)-excess S E d=(d:ℤ)*((S\A).card)+(mass S E A:ℤ)-E.card
  have hPart:A∪(S\A)=S:=by
    ext x
    simp only[mem_union,mem_sdiff]
    have h:=fun hx:x∈A=>h.1.1 hx
    tauto
  have hSum:=degree_sum hG
  have hi:mass S E A+mass S E (S\A)=2*E.card:=by
    unfold mass
    rw[←sum_union disjoint_sdiff,hPart,hSum]
  have hE1:∑x∈A,max 0 ((deg S E x:ℤ)-d)=0:=by
    apply sum_eq_zero
    intro x hx
    have hh:=optimal_order h hx hv
    change deg S E x≤d at hh
    omega
  have hE2:∑x∈S\A,max 0 ((deg S E x:ℤ)-d)=(mass S E (S\A):ℤ)-(d:ℤ)*(S\A).card:=by
    have hEq:∑x∈S\A,max 0 ((deg S E x:ℤ)-d)=∑x∈S\A,((deg S E x:ℤ)-d):=by
      apply sum_congr rfl
      intro x hx
      have hh:=hmin x hx
      change d≤deg S E x at hh
      omega
    rw[hEq,sum_sub_distrib]
    unfold mass
    push_cast
    simp[mul_comm]
  have he:excess S E d=(mass S E (S\A):ℤ)-(d:ℤ)*(S\A).card:=by
    unfold excess
    calc
      _ = ∑ x∈A∪(S\A),max 0 ((deg S E x:ℤ)-d) := by rw[hPart]
      _ = _ := by rw[sum_union disjoint_sdiff,hE1,hE2,zero_add]
  rw[he]
  omega

theorem cutoff_ge_three (hvz:BoundedVizing V) {S:Finset V}{E:Finset (V×V)}{A:Finset V}
    (hG:Good S E)(h:Optimal S E A){v:V}(hv:v∈S\A)
    (hmin:∀w∈S\A,deg S E v≤deg S E w)(hd:3≤deg S E v):
    ∃D,TD S E D∧D.card≤A.card:=by
  let d:=deg S E v
  obtain ⟨D,hD,hB⟩:=excess_from_vizing hvz d hd S E hG
  refine ⟨D,hD,?_⟩
  rw[excess_at_cutoff hG.1 h hv hmin] at hB
  have hC: (S\A).card+A.card=S.card:=by
    rw[card_sdiff_of_subset h.1.1]
    have ht:=card_le_card h.1.1
    omega
  have hslack:=cutoff_slack h hv
  by_contra! hn
  have hh:(d:ℤ)*(A.card+1)≤(d:ℤ)*D.card:=by
    apply mul_le_mul_of_nonneg_left _ (by omega)
    omega
  change (d:ℤ)*(S\A).card+(mass S E A:ℤ)-E.card≤(d:ℤ)*(S.card-D.card) at hB
  change E.card<mass S E A+d at hslack
  have he:(S.card:ℤ)=(S\A).card+A.card:=by omega
  rw[he] at hB
  linarith

end TotalAnnihilation
