module
public import AdverseWitness
@[expose] public section
namespace Cardoso
noncomputable section
open Finset
variable {q : ℕ} [NeZero q]
set_option linter.unusedSectionVars false

theorem stable_inj {S : Finset (Cell q)} (hS : stableCard (latin q) S) (a : Fin 3) :
    Set.InjOn (line a) (↑S : Set (Cell q)) := by
  intro u hu v hv he
  by_contra hd
  exact hS u hu v hv ((adj_iff_line u v).mpr ⟨hd,a,he⟩)

theorem stable_le {S : Finset (Cell q)} (hS : stableCard (latin q) S) : S.card ≤ q := by
  calc
    S.card = (S.image (line 0)).card := (Finset.card_image_of_injOn (stable_inj hS 0)).symm
    _ ≤ Fintype.card (ZMod q) := Finset.card_le_univ _
    _ = q := ZMod.card q

theorem stable_sum {S : Finset (Cell q)} (hS : stableCard (latin q) S) (hc:S.card=q)
    (a : Fin 3) : (∑ u∈S, line a u) = ∑ z : ZMod q,z := by
  have H : S.image (line a)=univ := Finset.eq_univ_of_card _
    (by rw [Finset.card_image_of_injOn (stable_inj hS a),hc,ZMod.card])
  calc
    _ = ∑ z∈S.image (line a),z := (Finset.sum_image (stable_inj hS a)).symm
    _ = _ := by rw [H]

theorem finEquiv_cast (i : Fin q) : ZMod.finEquiv q i = (i.val:ZMod q) := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    apply Fin.ext
    exact (ZMod.val_natCast_of_lt i.isLt).symm

theorem univ_zmod_sum :
    (∑ z : ZMod q,z) = ((∑ i∈Finset.range q,i : ℕ):ZMod q) := by
  rw [← (ZMod.finEquiv q).toEquiv.sum_comp (fun z : ZMod q=>z)]
  change (∑ i : Fin q, ZMod.finEquiv q i) = _
  simp_rw [finEquiv_cast]
  rw [Fin.sum_univ_eq_sum_range]
  exact (Nat.cast_sum _ _).symm

theorem univ_zmod_sum_nonzero (hq:6≤q) (he:Even q) : (∑ z : ZMod q,z)≠0 := by
  obtain ⟨m,hm⟩ := he
  have hq2 : q=2*m := by omega
  have hmul : (∑ i∈Finset.range q,i)*2=(m*(q-1))*2 := by
    calc
      _ = q*(q-1) := Finset.sum_range_id_mul_two q
      _ = (2*m)*(q-1) := congrArg (fun x : ℕ => x*(q-1)) hq2
      _ = _ := by ring
  have hs : (∑ i∈Finset.range q,i)=m*(q-1) := by omega
  rw [univ_zmod_sum,hs,Nat.cast_mul,Nat.cast_sub (show 1≤q by omega),ZMod.natCast_self,Nat.cast_one,zero_sub,mul_neg,mul_one]
  have hm0 : (m:ZMod q)≠0 := by
    simpa only [Nat.cast_zero] using small_cast_ne (q:=q) (a:=m) (b:=0) (by omega) (by omega) (by omega)
  exact neg_ne_zero.mpr hm0

theorem stable_lt (hq:6≤q) (he:Even q) {S : Finset (Cell q)}
    (hS:stableCard (latin q) S) : S.card<q := by
  have hle := stable_le hS
  by_contra! H
  have hc : S.card=q := by omega
  have h0 := stable_sum hS hc 0
  have h1 := stable_sum hS hc 1
  have h2 := stable_sum hS hc 2
  simp only [line_zero,line_one,line_two,Finset.sum_add_distrib] at h0 h1 h2
  rw [h0,h1] at h2
  exact univ_zmod_sum_nonzero hq he (add_eq_left.mp h2)

theorem adverse_not_Q (hq : 6≤q) (he : Even q) :
    adverseAt (latin q) 3 q ∧ ¬ QAt (latin q) q := by
  refine ⟨adverse_latin hq,?_⟩
  intro h
  obtain ⟨S,hS,hc⟩ := h.1
  exact (Nat.ne_of_lt (stable_lt hq he hS)) hc

end
end Cardoso
#print axioms Cardoso.adverse_not_Q
