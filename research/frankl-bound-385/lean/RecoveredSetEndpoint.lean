import RecoveredSetCounting
import RecoveredPeelFamily
open Real FranklEntropy
noncomputable section
namespace FranklRecovery.SetAdapter
open Scalar Features
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2600000

theorem bit_gt_385 {n:ℕ}(F:Finset (Fin n→Bool))(hF:F.Nonempty)(hc:bitUC F)
    (hne:∃a∈F,∃i:Fin n,a i=true)
    (hS:ScalarWitness)(hA:ArcWitness):∃i:Fin n,(385/1000+eps:ℝ)<bitFreq F i:=by
  classical
  by_cases hcard:F.card=1
  · obtain ⟨x,hx,i,hi⟩:=hne
    refine ⟨i,?_⟩
    obtain ⟨y,hy⟩:=Finset.card_eq_one.mp hcard
    have hxy:x=y:=by simpa [hy] using hx
    subst y
    rw [hy,bitFreq,Finset.filter_singleton]
    simp only [hi,ite_true,Finset.card_singleton,Nat.cast_one,div_one]
    norm_num [eps]
  let : Nonempty F:=⟨⟨hF.choose,hF.choose_spec⟩⟩
  let g:F→Fin n→Bool:=Subtype.val
  let j:F→F→F:=fun a b=>⟨unionBits id (a.val,b.val),hc _ a.property _ b.property⟩
  have ej:∀a b i,g (j a b) i=(g a i||g b i):=fun _ _ _=>rfl
  have card:1<Fintype.card F:= by rw [Fintype.card_coe];exact lt_of_le_of_ne (Finset.card_pos.mpr hF) (Ne.symm hcard)
  obtain ⟨i,h⟩:=finite_family_frequency_gt g Subtype.val_injective j ej card hS hA
  exact ⟨i,h.trans_eq (member_bit_mass F i)⟩

theorem full_union_closed_frequency_gt_385_if_scalar {X:Type}[DecidableEq X](F:Finset (Finset X))(hF:F.Nonempty)
    (hc:∀A∈F,∀B∈F,A∪B∈F)(hne:∃A∈F,A.Nonempty)
    (hS:ScalarWitness)(hA:ArcWitness):
    ∃x:X,(385/1000+eps:ℝ)<(F.filter (fun A=>x∈A)).card/(F.card:ℝ):=
  set_of_bool _ (fun _ G hG hC hN=>bit_gt_385 G hG hC hN hS hA) F hF hc hne
#print axioms full_union_closed_frequency_gt_385_if_scalar
end FranklRecovery.SetAdapter
