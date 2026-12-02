module
public import ParityEquality
public import SparsePaving
public import PolynomialEvent
public import BigDistinction
public import GenusTwoBase
public import FinTransfer
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid
noncomputable section
set_option linter.unusedSectionVars false

theorem H_inj_of_overlap {E:Type*}[DecidableEq E]{h r p:ℕ}(H:Fin h→Finset E)
    (hp:p < r)(hc:∀i,(H i).card=r)(hm:∀i j,i≠j→(H i∩H j).card=p) :
    Function.Injective H := by
  intro i j hh
  by_contra hne
  have he:=hm i j hne
  rw [hh,inter_self,hc] at he
  omega

theorem aug_pair_to_fin {g L r p:ℕ}(hg:3≤g)(hL:2≤L)(hp:p+2≤ r)
    (hN:r < Fintype.card (ParityGround g L true false))
    (hN':r < Fintype.card (ParityGround g L true true))
    (hc:∀i,(parityH g L true false i).card=r)(hc':∀i,(parityH g L true true i).card=r)
    (hm:∀i j,i≠j→(parityH g L true false i∩parityH g L true false j).card=p)
    (hm':∀i j,i≠j→(parityH g L true true i∩parityH g L true true j).card=p)
    (hdiff:Nat.card (CommonPoint (parityH g L true false))≠Nat.card (CommonPoint (parityH g L true true))) :
    ∃ M M':Matroid (Fin (Fintype.card (ParityGround g L true false))),
      M.E=Set.univ∧M'.E=Set.univ∧genusTutte M g=genusTutte M' g∧genusTutte M (g+1)≠genusTutte M' (g+1) := by
  let H:=parityH g L true false
  let H':=parityH g L true true
  have hin(i j:Fin g)(hij:i≠j):(H i∩H j).card+2≤ r:=by rw [hm i j hij]; exact hp
  have hin'(i j:Fin g)(hij:i≠j):(H' i∩H' j).card+2≤ r:=by rw [hm' i j hij]; exact hp
  obtain ⟨M,hE,hR,hd⟩:=sparse_paving_exists r H (by omega) hN hc hin
  obtain ⟨M',hE',hR',hd'⟩:=sparse_paving_exists r H' (by omega) hN' hc' hin'
  have he:genusTutte M g=genusTutte M' g:=by
    apply genus_eq_of_profileCount M M' r hR hR'
    intro q
    apply profileCount_eq_of_events M M' r H H' (by omega) hd hd' hc hc'
    exact all_events_eq_of_assigned H H' (by omega) (H_inj_of_overlap H (by omega : p < r) hc hm)
      (H_inj_of_overlap H' (by omega : p < r) hc' hm')
      (parity_assigned_aug (by omega : 0<L) r p (by omega) hc hc' hm hm')
  have hn:genusTutte M (g+1)≠genusTutte M' (g+1):=
    big_genus_ne M M' H H' (by omega) (by omega : p < r) hR hR' hd hd' hc hc' hm hm' hdiff
  have hcard:Fintype.card (ParityGround g L true false)=Fintype.card (ParityGround g L true true):=
    Fintype.card_congr (parityRelabel true ⟨0,by omega⟩)
  exact pair_to_fin M M' hE hE' hcard g he hn

theorem pure_pair_to_fin {L:ℕ}(hL:2≤L)
    (hN:Fintype.card (ParityGround 3 L false false)=4*L)
    (hN':Fintype.card (ParityGround 3 L false true)=4*L)
    (hc:∀i,(parityH 3 L false false i).card=2*L)(hc':∀i,(parityH 3 L false true i).card=2*L)
    (hm:∀i j,i≠j→(parityH 3 L false false i∩parityH 3 L false false j).card=L)
    (hm':∀i j,i≠j→(parityH 3 L false true i∩parityH 3 L false true j).card=L)
    (hmeet:∀x:ParityGround 3 L false false,¬∀i:Fin 3,x∈parityH 3 L false false i)
    (A:Tuple (ParityGround 3 L false true) 3)(hC:∀i,(A i).card=3*L)
    (hI:∀i j,i<j→∃t,A i∩A j=parityH 3 L false true t)
    (hU:∀i j,i<j→A i∪A j=univ) :
    ∃ M M':Matroid (Fin (Fintype.card (ParityGround 3 L false false))),
      M.E=Set.univ∧M'.E=Set.univ∧genusTutte M 2=genusTutte M' 2∧genusTutte M 3≠genusTutte M' 3 := by
  let H:=parityH 3 L false false
  let H':=parityH 3 L false true
  have hin(i j:Fin 3)(hij:i≠j):(H i∩H j).card+2≤2*L:=by rw [hm i j hij]; omega
  have hin'(i j:Fin 3)(hij:i≠j):(H' i∩H' j).card+2≤2*L:=by rw [hm' i j hij]; omega
  obtain ⟨M,hE,hR,hd⟩:=sparse_paving_exists (2*L) H (by omega) (by omega) hc hin
  obtain ⟨M',hE',hR',hd'⟩:=sparse_paving_exists (2*L) H' (by omega) (by omega) hc' hin'
  have he:genusTutte M 2=genusTutte M' 2:=by
    apply genus_eq_of_profileCount M M' (2*L) hR hR'
    intro q
    apply profileCount_eq_of_events M M' (2*L) H H' (by omega) hd hd' hc hc'
    exact all_events_eq_of_assigned H H' (by decide) (H_inj_of_overlap H (by omega : L<2*L) hc hm)
      (H_inj_of_overlap H' (by omega : L<2*L) hc' hm') (parity_assigned_pure_two (by omega))
  have hn:genusTutte M 3≠genusTutte M' 3:=by
    intro h
    have hh:=genus_event_eq M M' (2*L) hR hR' (profile_valid M _ _ hd hc)
      (profile_valid M' _ _ hd' hc') h (twoWitness L)
    have hEmpty:=two_witness_empty L (by omega) M H hN hc hd hmeet
    have hNonempty:=two_witness_nonempty L (by omega) M' H' hN' hc' hd' A hC hI hU
    have hz:Nat.card {A:Tuple (ParityGround 3 L false false) 3 // twoWitness L (genusProfile M A)}=0:=by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_eq_zero_iff.mpr hEmpty
    have hp:0<Nat.card {A:Tuple (ParityGround 3 L false true) 3 // twoWitness L (genusProfile M' A)}:=by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_pos_iff.mpr hNonempty
    omega
  exact pair_to_fin M M' hE hE' (hN.trans hN'.symm) 2 he hn

end
end GenusTutteStep
